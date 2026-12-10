"""Strategy identity follows resolved inputs, not include-directory contents."""
from pathlib import Path
import sys
from types import SimpleNamespace

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ('verification-orchestrator', 'vc-proving')]
from isabelle_backend import strategies
from isabelle_backend import process


def fixture_inputs(tmp_path, monkeypatch):
    source = tmp_path / 'rules.strategies'
    source.write_text('#include "used.h"\nrule', encoding='utf-8')
    includes = tmp_path / 'include'
    includes.mkdir()
    used = includes / 'used.h'
    used.write_text('/* declarations */', encoding='utf-8')
    monkeypatch.setattr(strategies, 'parsed_strategy_sources', lambda *a, **k: [source, used])
    def version(**kwargs):
        return strategies.strategy_inputs(tmp_path, source, [], ['include'],
                                         arch=kwargs.pop('arch', '32'),
                                         endian=kwargs.pop('endian', 'big'), **kwargs)
    return source, includes, used, version


def test_unused_headers_do_not_change_new_identity(tmp_path, monkeypatch):
    _, includes, used, version = fixture_inputs(tmp_path, monkeypatch)
    before, identity = version()
    (includes / 'unrelated.h').write_text('unused', encoding='utf-8')
    assert version() == (before, identity)
    used.write_text('changed declarations', encoding='utf-8')
    assert version()[1] != identity
    assert version(arch='64')[1] != version()[1]
    assert version(endian='little')[1] != version()[1]


def test_historical_format_keeps_original_directory_closure(tmp_path, monkeypatch):
    _, includes, _, version = fixture_inputs(tmp_path, monkeypatch)
    before, identity = version(input_format=4)
    assert before['format'] == 4
    (includes / 'unrelated.h').write_text('unused', encoding='utf-8')
    assert version(input_format=4)[1] != identity


def test_empty_declared_header_remains_an_input(tmp_path, monkeypatch):
    source, _, used, version = fixture_inputs(tmp_path, monkeypatch)
    monkeypatch.setattr(strategies, 'parsed_strategy_sources', lambda *a, **k: [source])
    used.write_text('', encoding='utf-8')
    payload, before = version()
    assert str(used.relative_to(tmp_path)) in payload['inputs']
    used.write_text('int newly_added;', encoding='utf-8')
    assert version()[1] != before


def test_imported_library_and_name_binding_remain_inputs(tmp_path, monkeypatch):
    _, includes, used, version = fixture_inputs(tmp_path, monkeypatch)
    library = tmp_path / 'Isabelle' / 'CaseLib.thy'
    library.parent.mkdir()
    library.write_text('theory CaseLib imports Main begin end', encoding='utf-8')
    used.write_text('/*@ Import Isabelle imports CaseLib */', encoding='utf-8')
    payload, first = version()
    assert str(library.relative_to(tmp_path)) in payload['inputs']
    (includes / 'unrelated.h').write_text('/*@ Import Isabelle imports Missing */', encoding='utf-8')
    assert version()[1] == first
    library.write_text('theory CaseLib imports Main begin definition value where "value = True" end', encoding='utf-8')
    assert version()[1] != first
    second = version()[1]
    used.write_text('/*@ Import Isabelle imports CaseLib */\n/*@ Printing Isabelle Name value := CaseLib.value */', encoding='utf-8')
    assert version()[1] != second


def test_include_shadowing_changes_resolved_identity(tmp_path, monkeypatch):
    source, _, _, version = fixture_inputs(tmp_path, monkeypatch)
    shadow = tmp_path / 'shadow'
    shadow.mkdir()
    (shadow / 'used.h').write_text('different declarations', encoding='utf-8')
    monkeypatch.setattr(strategies, 'parsed_strategy_sources', lambda *a, **k: [source])
    original = version()[1]
    alternate = strategies.strategy_inputs(tmp_path, source, [], ['shadow', 'include'], arch='32', endian='big')[1]
    assert original != alternate


def test_legacy_task_selects_saved_format(monkeypatch, tmp_path):
    seen = []
    def inputs(*args, **kwargs):
        seen.append(kwargs['input_format'])
        return {}, 'expected'
    monkeypatch.setattr(strategies, 'strategy_inputs', inputs)
    state = dict(task_kind='strategy', main_root=str(tmp_path), phase='strategy-generation',
                 target_files=dict(source_file='rules.strategies', formal_directory='output'),
                 backend_options=dict(dependency_files=[], include=[], arch='32', endian='big',
                                      strategy_version='expected', strategy_layout='source-tree-v1',
                                      strategy_inputs=dict(format=4)))
    assert strategies.strategy_input_errors(state) == []
    assert seen == [4]


def test_native_discovery_validates_recorded_bytes(tmp_path, monkeypatch):
    source = tmp_path / 'rules.strategies'
    source.write_text('rule', encoding='utf-8')
    header = tmp_path / 'used.h'
    header.write_text('original', encoding='utf-8')
    binary = tmp_path / ('bin/windows/StrategyCheck.exe' if strategies.os.name == 'nt'
                         else 'bin/linux/StrategyCheck')
    binary.parent.mkdir(parents=True)
    binary.write_bytes(b'fixture')
    def native(argv, **kwargs):
        output = Path(next(a.split('=', 1)[1] for a in argv if a.startswith('--isabelle-output-dir=')))
        (output / 'ISABELLE_GOALS.tsv').write_text(
            'input_dependency\t' + str(header) + '\t' + strategies.fingerprint(header) + '\n', encoding='utf-8')
        return SimpleNamespace(returncode=0, cleanup_incomplete=False, stdout='', stderr='')
    monkeypatch.setattr(process, 'run_contained_process', native)
    assert strategies.parsed_strategy_sources(tmp_path, source, [], arch='32', endian='big') == sorted([source, header])
    def changed(argv, **kwargs):
        result = native(argv, **kwargs)
        header.write_text('racing edit', encoding='utf-8')
        return result
    monkeypatch.setattr(process, 'run_contained_process', changed)
    with pytest.raises(ValueError, match='changed'):
        strategies.parsed_strategy_sources(tmp_path, source, [], arch='32', endian='big')


@pytest.mark.parametrize('mismatch', [None, 'resolved', 'legacy-input', 'profile', 'record-version', 'after-probe'])
def test_existing_legacy_reference_requires_both_input_checks(tmp_path, monkeypatch, mismatch):
    from copy import deepcopy
    source = tmp_path / 'rules.strategies'
    state = dict(main_root=str(tmp_path), strategy_dependencies=[
        dict(identity=str(source), run_id='original', version='old-version')])
    child = dict(main_root=str(tmp_path), backend='isabelle', task_kind='strategy', phase='vc-proving',
                 target_files=dict(source_file='rules.strategies'),
                 backend_options=dict(strategy_inputs=dict(format=4), strategy_layout=strategies.STRATEGY_LAYOUT,
                                      strategy_version='old-version', session='Rules', arch='32', endian='big',
                                      dependency_files=[], include=['original-search']))
    args = SimpleNamespace(isabelle_session='Rules', arch='32', endian='big', dependency_file=[], include=['new-search'])
    if mismatch == 'profile':
        args.endian = 'little'
    if mismatch == 'record-version':
        state['strategy_dependencies'][0]['version'] = 'wrong'
    calls = []
    def errors(_):
        calls.append('validate')
        return ['changed'] if mismatch == 'legacy-input' or (mismatch == 'after-probe' and len(calls) > 1) else []
    def inputs(root, path, dependencies, includes, **kwargs):
        return {}, ('changed-resolution' if mismatch == 'resolved' and includes == args.include else 'same-resolution')
    monkeypatch.setattr(strategies, '_load_state', lambda _: child)
    monkeypatch.setattr(strategies, 'strategy_input_errors', errors)
    monkeypatch.setattr(strategies, 'strategy_inputs', inputs)
    original_state, original_child = deepcopy(state), deepcopy(child)
    result = strategies.unchanged_existing_dependency(state, source, args)
    assert (result is child) if mismatch is None else (result is None)
    assert state == original_state and child == original_child


def test_replaced_completed_dependency_offers_normal_refresh(tmp_path, monkeypatch):
    state = dict(main_root=str(tmp_path), strategy_dependencies=[dict(run_id='old')])
    monkeypatch.setattr(strategies, '_load_state', lambda _: dict(phase='done'))
    monkeypatch.setattr(strategies, 'strategy_input_errors', lambda _: ['publication replaced'])
    import controller_invocations
    monkeypatch.setattr(controller_invocations, 'main_action', lambda s, command: dict(action=command, parent=s is state))
    assert strategies.dependency_actions(state) == [dict(action='prepare-dependencies', parent=True)]
