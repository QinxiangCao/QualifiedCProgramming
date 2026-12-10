"""Cache protocol checks; synthetic heap bytes are not kernel evidence."""
import importlib.util
import json
from pathlib import Path
import sys
from types import SimpleNamespace

import pytest

TOOLS = Path(__file__).resolve().parents[3] / 'Isabelle/CPredInterface/tools'
sys.path.insert(0, str(TOOLS))
import strategy_heap_cache as cache
import check_generated as checker


@pytest.fixture(autouse=True)
def isolated_process_registry(tmp_path, monkeypatch):
    import private_build
    from isabelle_backend import process
    monkeypatch.setenv('QCP_ISABELLE_PROCESS_DIRECTORY', str(tmp_path / 'processes'))
    monkeypatch.setattr(process, 'legacy_process_directory', lambda: None)


def fixture_entry(tmp_path):
    key = 'a' * 64
    root = tmp_path / 'cache'
    location = root / 'build_123456abcdef'
    location.mkdir(parents=True)
    heaps = tmp_path / 'heaps'
    heaps.mkdir()
    session = 'QCP_Strategy_Heap_' + key[:24] + '_123456abcdef'
    def files(name):
        return {'ROOT': 'session ' + name, 'Audit.thy': 'audit-source'}
    for name, text in files(session).items():
        (location / name).write_text(text, encoding='utf-8')
    heap = heaps / session
    heap.write_bytes(b'synthetic-heap')
    data = dict(key=key, directory=location.name, session=session, heap_sha256=cache.digest(heap))
    (root / 'receipt.json').write_text(json.dumps(data), encoding='utf-8')
    return root, key, files, heaps, heap


def test_checked_parent_changes_only_the_parent_not_strict_options():
    root = checker.check_session_root('Check', '', ['Audit'], parent='QCP_Strategy_Heap_test')
    assert 'session Check = QCP_Strategy_Heap_test +' in root
    assert 'quick_and_dirty=false' in root
    with pytest.raises(ValueError):
        checker.check_session_root('Check', '', ['Audit'], parent='HOL + theories Untrusted')


def test_stable_replay_sources_reuse_bytes_and_reject_changes(tmp_path):
    entry = tmp_path / 'entry'
    entry.mkdir()
    first, second = tmp_path / 'replay-one', tmp_path / 'replay-two'
    for package in (first, second):
        package.mkdir()
        (package / 'ROOT').write_text('session Strategy = HOL +')
        (package / 'rule_strategy_goal.thy').write_text('original')
    one = cache.stable_package_sources(entry, [first])[first.resolve()]
    two = cache.stable_package_sources(entry, [second])[second.resolve()]
    assert one == two
    assert (two / 'rule_strategy_goal.thy').read_text() == 'original'
    (second / 'rule_strategy_goal.thy').write_text('changed')
    with pytest.raises(ValueError, match='source differs'):
        cache.stable_package_sources(entry, [second])
    assert (one / 'rule_strategy_goal.thy').read_text() == 'original'


def test_library_discovery_excludes_cached_strategy_copies(tmp_path):
    from package_paths import annotated_library_files
    source = tmp_path / 'rule.h'
    source.write_text('/*@ Import Isabelle imports "Strategy_rule.rule_lib" */')
    public = tmp_path / 'Isabelle/examples/rule'
    cached = tmp_path / 'Isabelle/.cache/strategy_heaps/key/source_0'
    for directory in (public, cached):
        directory.mkdir(parents=True)
    (public / 'rule_lib.thy').write_text('theory rule_lib imports HOL.Main begin end')
    (cached / 'rule_lib.thy').write_text('stale cached copy must not be a source input')
    assert annotated_library_files(tmp_path, [source]) == [public / 'rule_lib.thy']


def test_replayed_math_ancestor_uses_same_stable_path_across_checks(tmp_path, monkeypatch):
    import package_replay
    entry = tmp_path / 'cache'
    entry.mkdir()
    ordinary = tmp_path / 'ordinary'
    ordinary.mkdir()
    (ordinary / 'ROOT').write_text('session Ordinary = HOL +')
    mappings = {}
    monkeypatch.setattr(package_replay, 'canonical_path',
        lambda path: mappings.get(str(Path(path).resolve()), str(Path(path).resolve())))
    results = []
    for attempt in ('first', 'second'):
        replay = tmp_path / attempt
        parent, child = replay / 'parent', replay / 'child'
        parent.mkdir(parents=True); child.mkdir()
        for directory, name in ((parent, 'Math_Ancestor'), (child, 'Strategy')):
            (directory / 'ROOT').write_text('session ' + name + ' = HOL +')
            (directory / (name + '.thy')).write_text(name)
            mappings[str(directory.resolve())] = str(tmp_path / 'canonical' / name)
        packages = cache.stable_source_packages([child], [ordinary, child, parent, parent])
        assert len(packages) == 2 and ordinary not in packages
        replacements = cache.stable_package_sources(entry, packages)
        results.append((replacements[parent.resolve()], replacements[child.resolve()]))
    assert results[0] == results[1]
    assert results[0][0] != results[0][1]
    (parent / 'Math_Ancestor.thy').write_text('changed ancestor')
    with pytest.raises(ValueError, match='source differs'):
        cache.stable_package_sources(entry, packages)


@pytest.mark.parametrize('field,value', [('profile', 'QCP64LE'), ('environment', {'version': 'changed'}),
    ('inputs', {'proof.thy': 'changed-proof'}), ('command', ['other-isabelle'])])
def test_cache_identity_binds_profile_tool_and_actual_inputs(field, value):
    args = dict(inputs={'proof.thy': 'proof'}, environment={'version': 'version'}, command=['isabelle'], profile='QCP32BE')
    original = cache.cache_key(**args)
    args[field] = value
    assert cache.cache_key(**args) != original


def test_verified_entry_and_corrupt_heap(tmp_path):
    root, key, files, heaps, heap = fixture_entry(tmp_path)
    assert cache.existing_entry(root, key, files, heaps)
    heap.write_bytes(b'corrupt')
    assert cache.existing_entry(root, key, files, heaps) is None


def test_missing_heap_and_changed_audit_are_not_reused(tmp_path):
    root, key, files, heaps, heap = fixture_entry(tmp_path)
    (root / 'build_123456abcdef/Audit.thy').write_text('changed', encoding='utf-8')
    assert cache.existing_entry(root, key, files, heaps) is None
    (root / 'build_123456abcdef/Audit.thy').write_text('audit-source', encoding='utf-8')
    heap.unlink()
    assert cache.existing_entry(root, key, files, heaps) is None


@pytest.mark.parametrize('directory', ['../../outside', '/outside', 'build_bad'])
def test_receipt_cannot_select_an_external_cache_directory(tmp_path, directory):
    root, key, files, heaps, _ = fixture_entry(tmp_path)
    data = json.loads((root / 'receipt.json').read_text())
    data['directory'] = directory
    (root / 'receipt.json').write_text(json.dumps(data), encoding='utf-8')
    assert cache.existing_entry(root, key, files, heaps) is None


def test_strict_audit_uses_original_qualified_theories(tmp_path):
    source = tmp_path / 'rules_strategy_goal.thy'
    source.write_text('theory rules_strategy_goal imports Main begin\n'
                      'locale rules_strategy_goal_Operations = begin\nend\nend\n',
                      encoding='utf-8')
    text = checker.audit_text('rules_strategy_goal_check', 'rules_strategy_goal', [], {}, 'QCP32BE', True,
        [source], source_imports={'rules_strategy_goal': 'Strategy.rules_strategy_goal',
                                 'rules_strategy_goal_check': 'Strategy.rules_strategy_goal_check'})
    assert 'imports Strategy.rules_strategy_goal_check Strategy.rules_strategy_goal' in text
    assert 'Transitive oracle dependency' in text
    assert 'Strategy correctness has an extra semantic premise' in text


def shared_library_packages(tmp_path):
    parent, child = tmp_path / 'parent', tmp_path / 'child'
    parent.mkdir(); child.mkdir()
    (parent / 'ROOT').write_text('session Parent_Strategy = HOL + theories shared_lib\n')
    (child / 'ROOT').write_text('session Child_Strategy = HOL + sessions Parent_Strategy\n')
    library = 'theory shared_lib imports Main begin lemma shared_fact: True by simp end\n'
    for directory in (parent, child):
        (directory / 'shared_lib.thy').write_text(library, encoding='utf-8')
    goal = child / 'child_strategy_goal.thy'
    goal.write_text('theory child_strategy_goal imports "Parent_Strategy.shared_lib" begin\n'
                    'locale child_strategy_goal_Operations = begin end\nend\n', encoding='utf-8')
    return parent, child, [child / 'shared_lib.thy', goal]


def test_combined_cache_audit_reuses_explicit_shared_library_identity(tmp_path):
    parent, child, sources = shared_library_packages(tmp_path)
    imports, inputs = cache.audit_source_imports('Child_Strategy', sources, [parent, child], checker)
    assert imports == {'shared_lib': 'Parent_Strategy.shared_lib',
                       'child_strategy_goal': 'Child_Strategy.child_strategy_goal'}
    assert inputs == {str(parent / 'shared_lib.thy'): cache.digest(parent / 'shared_lib.thy')}
    text = checker.audit_text('child_strategy_goal_check', 'child_strategy_goal', [], {},
        'QCP32BE', True, sources, source_imports=imports)
    assert 'Parent_Strategy.shared_lib' in text.splitlines()[0]
    assert 'Child_Strategy.shared_lib' not in text.splitlines()[0]
    assert 'val source_leaves = ["shared_lib", "child_strategy_goal"]' in text
    assert 'Missing local theory coverage' in text
    assert 'Transitive oracle dependency' in text
    assert 'Proof has a premise outside its rule context' in text


def test_cache_shared_library_cannot_hide_different_source_bytes(tmp_path):
    parent, child, sources = shared_library_packages(tmp_path)
    (child / 'shared_lib.thy').write_text('theory shared_lib imports Main begin end\n')
    with pytest.raises(ValueError, match='differs from explicitly imported ancestor'):
        cache.audit_source_imports('Child_Strategy', sources, [parent, child], checker)


def test_cache_shared_library_requires_unambiguous_registered_ancestor(tmp_path):
    parent, child, sources = shared_library_packages(tmp_path)
    other = tmp_path / 'other'
    other.mkdir()
    (other / 'ROOT').write_bytes((parent / 'ROOT').read_bytes())
    (other / 'shared_lib.thy').write_bytes((parent / 'shared_lib.thy').read_bytes())
    with pytest.raises(ValueError, match='missing or ambiguous'):
        cache.audit_source_imports('Child_Strategy', sources, [parent, child, other], checker)


def test_identical_bytes_without_explicit_import_do_not_merge_theory_owners(tmp_path):
    parent, child, sources = shared_library_packages(tmp_path)
    sources[1].write_text('theory child_strategy_goal imports shared_lib begin end\n')
    imports, inputs = cache.audit_source_imports('Child_Strategy', sources, [parent, child], checker)
    assert imports['shared_lib'] == 'Child_Strategy.shared_lib'
    assert not inputs


def test_hot_entry_does_not_launch_redundant_builds_and_corruption_rebuilds(tmp_path, monkeypatch):
    isa = tmp_path / 'Isabelle'
    isa.mkdir()
    package = tmp_path / 'strategy'
    package.mkdir()
    source = tmp_path / 'rules.strategies'
    source.write_text('rules', encoding='utf-8')
    for leaf in ('rules_strategy_goal', 'rules_strategy_proof', 'rules_strategy_goal_check'):
        (package / (leaf + '.thy')).write_text(leaf, encoding='utf-8')
    (package / 'ISABELLE_GOALS.tsv').write_text('input\t' + str(source) + '\n', encoding='utf-8')
    (package / 'ISABELLE_FILES.tsv').write_text('files', encoding='utf-8')
    (package / 'ROOT').write_text('root', encoding='utf-8')
    program = tmp_path / 'program'
    program.mkdir()
    (program / 'ISABELLE_GOALS.tsv').write_text('strategy_source\trules\t' + str(source) + '\tsha\n', encoding='utf-8')
    heaps = tmp_path / 'heaps'
    (heaps / 'ml').mkdir(parents=True)
    (heaps / 'ml' / cache.BASE).write_bytes(b'base')
    calls = []
    def run(command, **_):
        calls.append(command)
        if 'scala' in command:
            return SimpleNamespace(returncode=0, stdout='QCP_STRATEGY_HEAP_ENV=' + json.dumps(
                ['Isabelle2025-2', 'ml', str(heaps), 'home']), stderr='')
        if command[-1] != cache.BASE:
            (heaps / 'ml' / command[-1]).write_bytes(b'synthetic-heap')
        return SimpleNamespace(returncode=0)
    monkeypatch.setattr(cache.subprocess, 'run', run)
    import private_build
    monkeypatch.setattr(private_build, 'run_build', run)
    monkeypatch.setattr(cache, 'source_snapshot', lambda _isa, _dirs, inputs: dict(inputs))
    api = SimpleNamespace(ISA=isa, isabelle_path=str,
        shared_source_imports=checker.shared_source_imports,
        inspect=lambda path: (path, '', ['Strategy'], [], {
            'rules_strategy_goal.thy': '', 'rules_strategy_proof.thy': '',
            'rules_strategy_goal_check.thy': ''}, 'QCP32BE'),
        validate_sources=lambda *_, **__: None,
        audit_text=lambda *_, **__: 'theory Printer_VC_Audit imports Strategy.rules_strategy_goal_check begin end\n')
    args = SimpleNamespace(timeout=10, isabelle_command=['isabelle'], directory=[str(package)],
        generated=program, strategy_source=[], strategy_config_source=[])
    inputs = {str(package / 'rules_strategy_goal.thy'): cache.digest(package / 'rules_strategy_goal.thy')}
    first = cache.prepare(args, inputs, api)
    assert first['status'] == 'built-strict-entry'
    calls.clear()
    second = cache.prepare(args, inputs, api)
    assert second['status'] == 'validated-existing-entry' and second['parent'] == first['parent']
    assert not any('build' in command for command in calls)
    receipt = Path(second['receipt'])
    data = json.loads(receipt.read_text(encoding='utf-8'))
    data['heap_sha256'] = '0' * 64
    receipt.write_text(json.dumps(data), encoding='utf-8')
    repaired = cache.prepare(args, inputs, api)
    assert repaired['status'] == 'built-strict-entry' and repaired['parent'] != first['parent']
    assert (heaps / 'ml' / first['parent']).read_bytes() == b'synthetic-heap'


def test_current_directory_scan_cannot_hide_changed_validated_strategy(tmp_path):
    isa = tmp_path / 'Isabelle'
    (isa / 'integration').mkdir(parents=True)
    (isa / 'Lib').mkdir()
    (isa / 'Lib/Core.thy').write_text('core', encoding='utf-8')
    (isa / 'Lib/ROOT').write_text('root', encoding='utf-8')
    (isa / 'integration/PRODUCTION_THEORIES.json').write_text(json.dumps(
        {'theories': [{'path': 'Lib/Core.thy'}]}), encoding='utf-8')
    (isa / 'ROOTS').write_text('Lib', encoding='utf-8')
    (isa / 'afp.lock.json').write_text('{}', encoding='utf-8')
    package = tmp_path / 'strategy'
    package.mkdir()
    proof = package / 'rules_strategy_goal.thy'
    proof.write_text('original', encoding='utf-8')
    validated = {str(proof): cache.digest(proof)}
    assert cache.source_snapshot(isa, [package], validated)[str(proof)] == validated[str(proof)]
    proof.write_text('changed', encoding='utf-8')
    with pytest.raises(ValueError, match='changed after validation'):
        cache.source_snapshot(isa, [package], validated)
