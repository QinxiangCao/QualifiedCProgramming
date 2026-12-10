"""Empty library import extensions preserve frozen code and explicit recovery."""
import copy
import json
import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ("verification-orchestrator", "vc-proving")]

from isabelle_backend.generation import can_retry_library_import_freeze
from controller_rounds import derive_actions
from isabelle_backend.tooling import library_prefix_errors, library_prefix_preserved, library_surface
from spec_freeze import compare, extract, extract_lib


def frozen(text):
    return library_surface(text)["declarations"]["theory_prefix"]


@pytest.mark.parametrize("imports", [
    'Main "HOL-Computational_Algebra.Primes"',
    '"HOL-Computational_Algebra.Primes" Main',
    'Main (* import formatting *) "HOL-Computational_Algebra.Primes"',
])
def test_empty_seed_allows_new_imports_and_definitions(imports):
    seed = 'theory L imports Main begin end'
    current = f'theory L imports {imports} begin\ndefinition p where "p = True"\nend'
    assert library_prefix_preserved(frozen(seed), frozen(current))
    assert not library_prefix_errors(library_surface(seed), current)
    assert not compare({"lib": library_surface(seed)}, {"lib": library_surface(current)}, None)
    # Stored representation is not rewritten, including legacy run snapshots.
    assert json.loads(frozen(seed)) == ['theory', 'L', 'imports', 'Main', 'begin']


@pytest.mark.parametrize("header", [
    'theory X imports A B begin',
    'theory L imports A begin',
    'theory L imports B A begin',
    'theory L imports "A" B begin',
    'theory L imports A C begin',
    'theory L imports A B keywords "danger" :: thy_decl begin',
    'theory L imports A B abbrevs "x" = "y" begin',
])
def test_empty_seed_keeps_theory_and_each_import_in_order(header):
    seed = 'theory L imports A B begin end'
    assert not library_prefix_preserved(frozen(seed), frozen(header + ' end'))
    assert compare({"lib": library_surface(seed)}, {"lib": library_surface(header + ' end')}, None)


def test_import_multiplicity_and_quoted_begin():
    assert not library_prefix_preserved(frozen('theory L imports A A begin end'),
                                        frozen('theory L imports A B begin end'))
    assert not library_prefix_preserved(frozen('theory L imports A begin end'),
                                        frozen('theory L imports A A B begin end'))
    assert library_prefix_preserved(frozen('theory L imports "begin" begin end'),
                                    frozen('theory L imports "begin" B begin lemma p: True by simp end'))


@pytest.mark.parametrize("body", [
    'definition p where "p = True"',
    'locale L = fixes x :: int begin lemma p: "x = x" by simp end',
    'context fixes x :: int begin lemma p: "x = x" by simp end',
    'text ‹Documentation with begin imports end›',
])
def test_nonempty_library_keeps_exact_header_and_body(body):
    seed = 'theory L imports Main begin ' + body + ' end'
    assert not library_prefix_preserved(frozen(seed), frozen(seed.replace('imports Main', 'imports Main Other')))
    assert library_prefix_preserved(frozen(seed), frozen(seed.removesuffix('end') + 'lemma q: True by simp end'))
    assert not library_prefix_preserved(frozen(seed), frozen(seed.replace(body, 'text ‹inserted› ' + body)))


def test_new_import_does_not_unfreeze_C_specifications():
    before = {'specs': {'f': 'Require x > 0'}, 'lib': library_surface('theory L imports Main begin end')}
    after = {'specs': {'f': 'Require x >= 0'}, 'lib': library_surface('theory L imports Main Other begin end')}
    findings = compare(before, after, None)
    assert len(findings) == 1 and findings[0]['section'] == 'specs'


def test_rocq_import_checks_are_unchanged():
    seed = 'Require Import A.\nDefinition p := True.\n'
    extended = seed.replace('Require Import A.', 'Require Import A.\nRequire Import B.')
    baseline = {'lib': extract_lib(seed)}
    assert not compare(baseline, {'lib': extract_lib(extended)}, None)
    assert compare(baseline, {'lib': extract_lib(extended.replace('Import A.', 'Import C.'))}, None)


@pytest.mark.parametrize("before,after", [('[]', '[]'), ('{}', '[]'), ('invalid', '[]'), ('[1]', '[1]')])
def test_malformed_prefix_fails_closed(before, after):
    assert not library_prefix_preserved(before, after)


@pytest.fixture
def blocked_import_case(tmp_path):
    c = tmp_path / 'input.c'
    c.write_text('int f(int x) /*@ Require x > 0 Ensure __return > 0 */ {return x;}', encoding='utf-8')
    lib = tmp_path / 'L.thy'
    lib.write_text('theory L imports Main begin end', encoding='utf-8')
    baseline = extract(c, lib)
    lib.write_text('theory L imports Main "HOL-Computational_Algebra.Primes" begin '
                   'definition p where "p = True" end', encoding='utf-8')
    blocker = dict(failure_class='infrastructure', kind='isabelle-library-import-freeze', vcs=[],
                   message='required import changes empty seed prefix', repair_boundary='library import check')
    attempt = dict(attempt_id='case-annotation-r1', phase='annotation', status='blocked', blocker=blocker,
                   owner='annotation/run')
    return dict(backend='isabelle', task_kind='program', phase='annotation', case='case', run_id='run',
                main_root=str(tmp_path), report_root=str(tmp_path / 'reports'), run_root=str(tmp_path / 'runs'),
                formal_case_lib_policy='create', run_control={'status': 'active'},
                target_files={'c_file': 'input.c', 'formal_case_lib': 'L.thy'},
                spec_freeze={'functions': ['f'], 'baseline': baseline},
                current={'annotation': attempt['attempt_id'], 'vc-checking': None, 'vc-proving': None},
                attempts={attempt['attempt_id']: attempt}, current_blockers=[blocker], pending_retry=None)


def test_recovery_only_offers_explicit_retry_without_mutation(blocked_import_case):
    state = blocked_import_case
    before = copy.deepcopy(state)
    assert can_retry_library_import_freeze(state)
    actions = derive_actions(state)
    assert len(actions) == 1
    assert actions[0]['action'] == 'retry-round'
    assert actions[0]['phase'] == 'annotation'
    assert actions[0]['previous_attempt'] == 'case-annotation-r1'
    assert state == before


@pytest.mark.parametrize('change', ['rocq', 'paused', 'present', 'phase', 'running', 'other-blocker',
                                   'publication', 'changed-C-spec', 'removed-import', 'nonempty-seed', 'missing-C'])
def test_recovery_rejects_unrelated_or_still_invalid_inputs(blocked_import_case, change):
    state = blocked_import_case
    root = Path(state['main_root'])
    if change == 'rocq': state['backend'] = 'rocq'
    if change == 'paused': state['run_control']['status'] = 'paused'
    if change == 'present': state['formal_case_lib_policy'] = 'present'
    if change == 'phase': state['phase'] = 'vc-checking'
    if change == 'running': state['attempts']['other'] = {'phase': 'vc-checking', 'status': 'running'}
    if change == 'other-blocker': state['current_blockers'].append({'failure_class': 'infrastructure', 'kind': 'other'})
    if change == 'publication': state['final_apply'] = {'status': 'applied'}
    if change == 'changed-C-spec':
        c = root / 'input.c'
        c.write_text(c.read_text(encoding='utf-8').replace('x > 0', 'x >= 0'), encoding='utf-8')
    if change == 'removed-import': (root / 'L.thy').write_text('theory L imports Other begin end', encoding='utf-8')
    if change == 'nonempty-seed':
        state['spec_freeze']['baseline']['lib'] = library_surface('theory L imports Main begin lemma p: True by simp end')
    if change == 'missing-C': (root / 'input.c').unlink()
    assert not can_retry_library_import_freeze(state)
    assert not derive_actions(state)
