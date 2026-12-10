"""Historical feedback binds to its own generated package, never current names."""
import hashlib
import json
import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ('verification-orchestrator', 'vc-proving')]
from isabelle_backend import history as history
from controller_state import attempt_paths


def put(root, path, data):
    path = root / path
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


@pytest.fixture
def package(tmp_path):
    target = dict(c_file='QCP_examples/demo/c.c', formal_directory='Isabelle/examples/demo/c',
        formal_case_lib='Isabelle/examples/demo/c/c_lib.thy')
    for role, suffix in [('goal_file', 'goal'), ('proof_auto_file', 'proof_auto'),
                         ('proof_manual_file', 'proof_manual'), ('goal_check_file', 'goal_check')]:
        target[role] = target['formal_directory'] + '/c_' + suffix + '.thy'
    state = dict(backend='isabelle', case='c', run_id='c-20261102000000', main_root=str(tmp_path),
        run_root=str(tmp_path / 'verification_runs/c-20261102000000'),
        report_root=str(tmp_path / 'reports/c-20261102000000'), target_files=target,
        backend_options={'input_mode':'source-annotations'})
    annotation = dict(attempt_id='c-annotation-r1', phase='annotation', status='accepted')
    review = dict(attempt_id='c-vc-checking-r1', phase='vc-checking', source_annotation=annotation['attempt_id'])
    state['attempts'] = {item['attempt_id']: item for item in [annotation, review]}
    c = b'int c(void) {return 0;}\n'
    put(tmp_path, target['c_file'], c)
    manual = b'''theory c_proof_manual imports c_goal begin
context fixes p :: "'a itself => bool" begin
lemma proof_of_v_split_goal_1: "p TYPE('a)" sorry
lemma proof_of_v [c_proofs]: "p TYPE('a)" sorry
end end
'''
    for role in history.GENERATED:
        put(tmp_path, target[role], manual if role == 'proof_manual_file' else (role+'\n').encode())
    formal = Path(target['formal_directory'])
    manifest = ('interface_version\t6\ninput_mode\tsource-annotations\ninput_sha256\t'+history._sha(c)+
        "\ngoal\tv\tprimary-manual\ngoal\tv_split_goal_1\tsplit\n"
        "type_parameter\tv\tA\t'a\thol-nonempty-type\n")
    put(tmp_path, formal / 'ISABELLE_GOALS.tsv', manifest.encode())
    files = ''.join(Path(target[role]).name+'\t'+history._sha((tmp_path / target[role]).read_bytes())+'\n'
                    for role in history.GENERATED)
    put(tmp_path, formal / 'ISABELLE_FILES.tsv', files.encode())
    put(tmp_path, formal / 'ROOT', b'session Case = HOL + theories c_goal\n')
    put(tmp_path, formal / 'GENERATION_TOOL.json', b'{}\n')
    return state, annotation, review


def archive(package):
    state, annotation, _ = package
    dest = attempt_paths(state, annotation)['after']
    history.archive_annotation(state, annotation, 'after', dest)
    return dest


def test_new_history_is_self_contained_and_idempotent(package):
    state, annotation, review = package
    dest = archive(package)
    before = (dest / history.HISTORY_RECORD).read_bytes()
    history.archive_annotation(state, annotation, 'after', dest)
    assert (dest / history.HISTORY_RECORD).read_bytes() == before
    Path(state['main_root'], state['target_files']['proof_manual_file']).write_text('current changed')
    index = history.historical_manual_index(state, review['attempt_id'], dest / state['target_files']['proof_manual_file'])
    assert index['top_level'] == ['v']
    assert index['split_goals']['v'] == ['v_split_goal_1']
    assert "TYPE('a)" in index['by_name']['v']['statement']


def test_parsed_header_annotations_are_archived_and_checked(package):
    state, annotation, review = package
    root = Path(state['main_root'])
    source = root / state['target_files']['c_file']
    header = source.with_name('bindings.h')
    header.write_text('/*@ Printing Isabelle Name p := Library.p */\n', encoding='utf-8')
    source.write_text('#include "bindings.h"\nint c(void) {return 0;}\n', encoding='utf-8')
    manifest = root / state['target_files']['formal_directory'] / 'ISABELLE_GOALS.tsv'
    lines = [line for line in manifest.read_text().splitlines() if not line.startswith('input_sha256\t')]
    lines += ['input_sha256\t'+history._sha(source.read_bytes()),
              'input_dependency\t'+str(header)+'\t'+history._sha(header.read_bytes())]
    manifest.write_text('\n'.join(lines)+'\n', encoding='utf-8')
    dest = archive(package)
    relative = header.relative_to(root)
    assert (dest / relative).read_bytes() == header.read_bytes()
    header.write_text('/*@ Printing Isabelle Name p := Other.p */\n', encoding='utf-8')
    index = history.historical_manual_index(state, review['attempt_id'], dest / state['target_files']['proof_manual_file'])
    assert index['top_level'] == ['v']
    with pytest.raises(ValueError, match='changed|mismatch|conflict'):
        history.archive_annotation(state, annotation, 'after', dest)


@pytest.mark.parametrize('change', ['manifest', 'type', 'context', 'identity', 'inventory'])
def test_history_tampering_is_rejected(package, change):
    state, _, review = package
    dest = archive(package)
    if change in {'identity', 'inventory'}:
        record = json.loads((dest / history.HISTORY_RECORD).read_text())
        if change == 'identity': record['attempt_id'] = 'other'
        else: record['files'].pop(state['target_files']['goal_file'])
        (dest / history.HISTORY_RECORD).write_text(json.dumps(record))
    else:
        relative = (Path(state['target_files']['formal_directory']) / 'ISABELLE_GOALS.tsv'
                    if change == 'manifest' else Path(state['target_files']['proof_manual_file']))
        path = dest / relative
        path.write_bytes(path.read_bytes() + b' changed')
    with pytest.raises(ValueError):
        history.historical_manual_index(state, review['attempt_id'], dest / state['target_files']['proof_manual_file'])


def legacy(package):
    state, annotation, _ = package
    root, target = Path(state['main_root']), state['target_files']
    dest = attempt_paths(state, annotation)['after']
    hashes = {}
    for role in ('c_file', *history.GENERATED):
        data = (root / target[role]).read_bytes()
        put(dest, target[role], data)
        hashes[Path(target[role]).name] = history._sha(data)
    manifest = root / target['formal_directory'] / 'ISABELLE_GOALS.tsv'
    hashes['ISABELLE_GOALS.tsv'] = history._sha(manifest.read_bytes())
    receipt = attempt_paths(state, annotation)['directory'] / 'generated-goals-check.json'
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.write_text(json.dumps(dict(mode='goals', status='goals-typechecked', returncode=0, input_sha256=hashes)))
    return dest, receipt


def test_legacy_recovers_only_verified_manifest(package):
    state, _, review = package
    dest, _ = legacy(package)
    manual = dest / state['target_files']['proof_manual_file']
    original = manual.read_bytes()
    assert history.historical_manual_index(state, review['attempt_id'], manual)['top_level'] == ['v']
    assert manual.read_bytes() == original
    assert (dest / 'ISABELLE_HISTORY_RECOVERY.json').is_file()
    assert history.historical_manual_index(state, review['attempt_id'], manual)['top_level'] == ['v']


@pytest.mark.parametrize('change', ['missing-receipt', 'bad-receipt', 'manifest', 'current-goal', 'history-goal'])
def test_legacy_recovery_rejects_unbound_inputs(package, change):
    state, _, review = package
    dest, receipt = legacy(package)
    root, target = Path(state['main_root']), state['target_files']
    if change == 'missing-receipt': receipt.unlink()
    elif change == 'bad-receipt': receipt.write_text('{}')
    else:
        path = (root / target['formal_directory'] / 'ISABELLE_GOALS.tsv' if change == 'manifest' else
                (root if change == 'current-goal' else dest) / target['goal_file'])
        path.write_bytes(path.read_bytes() + b'changed')
    with pytest.raises(ValueError):
        history.historical_manual_index(state, review['attempt_id'], dest / target['proof_manual_file'])
    assert not (dest / target['formal_directory'] / 'ISABELLE_GOALS.tsv').exists()


def test_archive_does_not_overwrite_existing_history(package):
    state, annotation, _ = package
    dest = archive(package)
    existing = (dest / history.HISTORY_RECORD).read_bytes()
    Path(state['main_root'], state['target_files']['goal_file']).write_text('changed')
    with pytest.raises(ValueError): history.archive_annotation(state, annotation, 'after', dest)
    assert (dest / history.HISTORY_RECORD).read_bytes() == existing


def test_before_stage_preserves_stale_generated_bytes(package):
    state, annotation, _ = package
    Path(state['main_root'], state['target_files']['c_file']).write_text('new annotation')
    history.archive_annotation(state, annotation, 'before', attempt_paths(state, annotation)['before'])


def test_interrupted_archive_can_resume_without_accepting_partial_history(package, monkeypatch):
    state, annotation, review = package
    dest = attempt_paths(state, annotation)['after']
    original = history._put_missing
    def interrupt(root, path, data):
        if path == history.HISTORY_RECORD: raise OSError('interrupted')
        original(root, path, data)
    with monkeypatch.context() as patch:
        patch.setattr(history, '_put_missing', interrupt)
        with pytest.raises(OSError): history.archive_annotation(state, annotation, 'after', dest)
    assert not (dest / history.HISTORY_RECORD).exists()
    history.archive_annotation(state, annotation, 'after', dest)
    assert history.historical_manual_index(state, review['attempt_id'], dest / state['target_files']['proof_manual_file'])['top_level'] == ['v']


@pytest.mark.parametrize('change', [None, 'type', 'context', 'goal', 'mid-context'])
def test_group_feedback_uses_historical_context_and_types(package, change):
    from isabelle_backend.proving import add_imports
    state, annotation, _ = package
    dest = archive(package)
    task = dict(attempt_id='c-vc-proving-r1', phase='vc-proving',
                source_annotation=annotation['attempt_id'], helper_theory='c_proof_lib')
    state['attempts'][task['attempt_id']] = task
    group = Path(state['run_root']) / 'group'
    manual = group / 'c_proof_manual.thy'
    expected = add_imports((dest / state['target_files']['proof_manual_file']).read_text(), ['c_proof_lib'])
    if change == 'type': expected = expected.replace("p TYPE('a)", "p TYPE('b)")
    if change == 'context': expected = expected.replace('context fixes p', 'context fixes q')
    if change == 'mid-context':
        expected = expected.replace('lemma proof_of_v [', 'context assumes extra: False begin\nlemma proof_of_v [')
        expected = expected.replace('end end', 'end end end')
    put(group, manual.name, expected.encode())
    for role in ['goal_file', 'proof_auto_file']:
        data = (dest / state['target_files'][role]).read_bytes()
        put(group, Path(state['target_files'][role]).name, data + (b'changed' if change == 'goal' else b''))
    if change:
        with pytest.raises(ValueError): history.historical_manual_index(state, task['attempt_id'], manual)
    else:
        assert history.historical_manual_index(state, task['attempt_id'], manual)['top_level'] == ['v']


def blocker(name='v', parent=None):
    return dict(failure_class='dependency-gap', kind='generated-input',
                vcs=[dict(name=name, parent=parent, annotation_location='return')],
                message='source type binding', repair_boundary='generation')


def test_retry_sources_selects_isabelle_not_rocq(package, monkeypatch):
    import controller_attempts as attempts
    state, _, review = package
    dest = archive(package)
    manual = dest / state['target_files']['proof_manual_file']
    monkeypatch.setattr(attempts, '_feedback', lambda *_: (
        dict(attempt_id=review['attempt_id'], phase='vc-checking'), {'blocker': blocker()}, manual))
    def wrong_parser(*_): raise AssertionError('Rocq parser selected for Isabelle')
    monkeypatch.setattr(attempts, 'manual_vc_index', wrong_parser)
    before = json.dumps(state, sort_keys=True)
    _, failed = attempts._retry_sources(state, review['attempt_id'])
    assert failed[0]['name'] == 'v'
    assert json.dumps(state, sort_keys=True) == before


def test_retry_sources_keeps_rocq_parser_and_latest_feedback(tmp_path, monkeypatch):
    import controller_attempts as attempts
    manual = tmp_path / 'old.v'
    manual.write_text('Lemma v : True. Proof. Abort.\n')
    state = dict(backend='rocq', run_root=str(tmp_path), attempts={'r': {'phase': 'vc-checking'}})
    def wrong_parser(*_): raise AssertionError('Isabelle parser selected for Rocq')
    monkeypatch.setattr(history, 'historical_manual_index', wrong_parser)
    report = {'blocker': blocker()}
    monkeypatch.setattr(attempts, '_feedback', lambda *_: (dict(attempt_id='r', phase='vc-checking'), report, manual))
    _, first = attempts._retry_sources(state, 'r')
    report['blocker']['message'] = 'latest feedback'
    _, second = attempts._retry_sources(state, 'r')
    assert first[0]['name'] == 'v' and second[0]['message'] == 'latest feedback'


@pytest.mark.parametrize('name,parent', [('v', 'wrong'), ('unknown', None)])
def test_retry_sources_rejects_wrong_vc_or_parent(package, monkeypatch, name, parent):
    import controller_attempts as attempts
    state, _, review = package
    dest = archive(package)
    monkeypatch.setattr(attempts, '_feedback', lambda *_: (
        dict(attempt_id=review['attempt_id'], phase='vc-checking'),
        {'blocker': blocker(name, parent)}, dest / state['target_files']['proof_manual_file']))
    with pytest.raises(ValueError): attempts._retry_sources(state, review['attempt_id'])


def test_rocq_archive_does_not_delegate_to_isabelle(package, monkeypatch):
    import controller_state
    state, annotation, _ = package
    state['backend'] = 'rocq'
    def wrong_archive(*_): raise AssertionError('Isabelle history selected for Rocq')
    monkeypatch.setattr(history, 'archive_annotation', wrong_archive)
    controller_state._archive_annotation_stage(state, annotation, 'after')
    dest = attempt_paths(state, annotation)['after']
    assert (dest / state['target_files']['proof_manual_file']).is_file()
    assert not (dest / history.HISTORY_RECORD).exists()


@pytest.mark.parametrize('foreign', [False, True])
def test_group_retry_checks_assignment_again(package, monkeypatch, foreign):
    import controller_attempts as attempts
    from types import SimpleNamespace
    from isabelle_backend.proving import add_imports
    state, annotation, _ = package
    dest = archive(package)
    task = dict(attempt_id='c-vc-proving-r1', phase='vc-proving', source_annotation=annotation['attempt_id'],
                helper_theory='c_proof_lib', groups={'g': {'status': 'blocked'}})
    state['attempts'][task['attempt_id']] = task
    group = Path(state['run_root']) / 'group'
    manual = group / 'c_proof_manual.thy'
    put(group, manual.name, add_imports((dest / state['target_files']['proof_manual_file']).read_text(), ['c_proof_lib']).encode())
    for role in ['goal_file', 'proof_auto_file']:
        put(group, Path(state['target_files'][role]).name, (dest / state['target_files'][role]).read_bytes())
    assignment = {'id': 'g', 'witnesses': [{'name': 'other' if foreign else 'v'}]}
    monkeypatch.setattr(attempts, '_feedback_context', lambda *_: SimpleNamespace(groups=[assignment]))
    monkeypatch.setattr(attempts, '_feedback', lambda _, identifier: (
        dict(attempt_id=identifier, phase='group'), {'blocker': blocker()}, manual))
    if foreign:
        with pytest.raises(ValueError, match='unassigned'): attempts._retry_sources(state, task['attempt_id'])
    else:
        _, failed = attempts._retry_sources(state, task['attempt_id'])
        assert failed[0]['source_attempt'] == task['attempt_id'] + ':g'


def test_legacy_recovery_interruption_is_replayable(package, monkeypatch):
    state, _, review = package
    dest, _ = legacy(package)
    manual = dest / state['target_files']['proof_manual_file']
    original = history._put_missing
    def interrupt(root, path, data):
        if path == 'ISABELLE_HISTORY_RECOVERY.json': raise OSError('interrupted')
        original(root, path, data)
    with monkeypatch.context() as patch:
        patch.setattr(history, '_put_missing', interrupt)
        with pytest.raises(OSError): history.historical_manual_index(state, review['attempt_id'], manual)
    assert not (dest / 'ISABELLE_HISTORY_RECOVERY.json').exists()
    assert history.historical_manual_index(state, review['attempt_id'], manual)['top_level'] == ['v']


def test_wrong_backend_cannot_use_isabelle_history(package):
    state, annotation, _ = package
    state['backend'] = 'rocq'
    with pytest.raises(ValueError, match='another backend'): archive(package)


def test_zero_obligation_manifest_is_supported():
    assert history._rows(b'interface_version\t6\ninput_mode\tsource-annotations\nprofile\tQCP32BE\n')


@pytest.mark.parametrize('version', ['4', '5'])
def test_parameterized_history_requires_its_original_controller(version):
    with pytest.raises(ValueError, match='original controller'):
        history._rows(('interface_version\t'+version+'\ninput_mode\tsource-annotations\nprofile\tQCP32BE\n').encode())


@pytest.mark.parametrize('payload', [
    b'goal\tv\tprimary-manual\ngoal\tv\tsplit\n',
    b'goal\tv\tunknown\n', b'type_parameter\tmissing\tA\t\x27a\thol-nonempty-type\n'])
def test_manifest_identity_errors_are_rejected(payload):
    with pytest.raises(ValueError): history._rows(b'interface_version\t6\ninput_mode\tsource-annotations\n'+payload)


def test_rocq_group_retry_aggregates_only_blocked_groups(tmp_path, monkeypatch):
    import controller_attempts as attempts
    from types import SimpleNamespace
    groups = [{'id': name} for name in ['one', 'two', 'accepted']]
    task = {'phase': 'vc-proving', 'groups': {g['id']: {'status':
        'accepted' if g['id'] == 'accepted' else 'blocked'} for g in groups}}
    state = {'backend': 'rocq', 'run_root': str(tmp_path), 'attempts': {'r': task}}
    monkeypatch.setattr(attempts, '_context', lambda *_: SimpleNamespace(groups=groups))
    def feedback(_, identifier):
        name = identifier.partition(':')[2]
        manual = tmp_path / (name + '.v')
        manual.write_text('Lemma ' + name + ' : True. Proof. Abort.\n')
        report = blocker(name)
        report['message'] = 'current ' + name
        return {'attempt_id': identifier, 'phase': 'group'}, {'blocker': report}, manual
    monkeypatch.setattr(attempts, '_feedback', feedback)
    _, failed = attempts._retry_sources(state, 'r')
    assert [item['name'] for item in failed] == ['one', 'two']
    assert [item['message'] for item in failed] == ['current one', 'current two']


def test_isabelle_repaired_manual_can_move_to_auto(package):
    from controller_round_checks import _annotation_obligations
    from controller_state import _manual_obligations
    from annotation_design import annotation_plan_errors
    state, _, _ = package
    root, target = Path(state['main_root']), state['target_files']
    manifest = root / target['formal_directory'] / 'ISABELLE_GOALS.tsv'
    manifest.write_text("interface_version\t6\ninput_mode\tsource-annotations\ngoal\tv\tprimary-auto\ntype_parameter\tv\tA\t'a\thol-nonempty-type\n")
    (root / target['proof_manual_file']).write_text('theory c_proof_manual imports c_goal begin end\n')
    (root / target['proof_auto_file']).write_text('theory c_proof_auto imports c_goal begin\nlemma proof_of_v: "vc.v TYPE(\x27a)" sorry\nend\n')
    failed = [dict(source_attempt='old', name='old_v', parent=None, annotation_location='return',
                   manual='/old.thy', message='generation mismatch')]
    plan = dict(version=2, status='ready', function_specs=[], loop_invariants=[], new_predicates=[],
        vc_comparisons=[dict(source=dict(attempt='old', name='old_v', annotation_location='return'),
            current=['v'], old_gap='generation mismatch', change='new generated identity', result='resolved')])
    assert _manual_obligations(state)['top_level'] == []
    assert not annotation_plan_errors(plan, failed_vcs=failed, current_vcs=_annotation_obligations(state))


def test_original_group_resolution_does_not_read_current_case(package):
    state, annotation, review = package
    dest = archive(package)
    plan = {'groups': [{'id': 'g', 'estimated_difficulty': 1, 'witnesses': [
        {'name': 'v', 'proof_mode': 'LLM_pre_process', 'strategy': 'original type schema'}]}]}
    plan_path = attempt_paths(state, review)['group_plan']
    put(plan_path.parent, plan_path.name, json.dumps(plan).encode())
    task = dict(attempt_id='c-vc-proving-r1', phase='vc-proving', source_annotation=annotation['attempt_id'],
                source_vc_checking=review['attempt_id'], helper_theory='c_proof_lib')
    state['attempts'][task['attempt_id']] = task
    root = Path(state['main_root'])
    for role in history.GENERATED:
        (root / state['target_files'][role]).unlink()
    (root / state['target_files']['formal_directory'] / 'ISABELLE_GOALS.tsv').unlink()
    context = history.historical_proving_context(state, task)
    assert [g['id'] for g in context.groups] == ['g']
    assert context.groups[0]['witnesses'][0]['name'] == 'v'
    assert context.files['c_proof_manual.thy'] == (dest / state['target_files']['proof_manual_file']).read_bytes()
