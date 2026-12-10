"""Rocq retry lifecycle using the current controller contract, without prover mocks as acceptance evidence."""
import io
import json
import sys
from contextlib import redirect_stdout
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(SCRIPTS / name) for name in ('verification-orchestrator', 'vc-proving')]
import controller
import controller_rounds
import controller_state


def cli(root, *args):
    with redirect_stdout(io.StringIO()) as output:
        code = controller.main(['--main-root', str(root), *args])
    return code, json.loads(output.getvalue())


def prepared_retry(root):
    c_file = root / 'QCP_examples/demo/c.c'
    c_file.parent.mkdir(parents=True)
    c_file.write_text('int c(void) /*@ Require emp Ensure __return == 0 && emp */ {return 0;}\n')
    code, created = cli(root, 'init-run', '--case', 'c', '--backend', 'rocq',
                        '--target-c-file', str(c_file), '--formal-case-lib-policy', 'absent')
    assert code == 0
    run = Path(created['run_root'])
    _, step = cli(root, 'step', '--run', run.name)
    action = step['next_actions'][0]
    assert cli(root, 'claim-attempt', '--run', run.name, '--next-action', action['id'], '--owner', action['owner'])[0] == 0
    state = controller_state._load_state(run)
    annotation = state['attempts'][state['current']['annotation']]
    # A lifecycle fixture establishes input facts, not a real proof receipt.
    for role in controller_state.GENERATED_KEYS:
        path = root / state['target_files'][role]
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text('Lemma v : True. Proof. Abort.\n' if role == 'proof_manual_file' else '(* generated fixture *)\n')
    controller_state._archive_annotation_stage(state, annotation, 'after')
    annotation['status'] = 'accepted'
    review = controller_rounds.new_attempt(state, 'vc-checking')
    controller_state._save_state(run, state)
    _, step = cli(root, 'step', '--run', run.name)
    action = step['next_actions'][0]
    assert cli(root, 'claim-attempt', '--run', run.name, '--next-action', action['id'], '--owner', action['owner'])[0] == 0
    paths = controller_state.attempt_paths(state, review)
    report = dict(status='blocked', blocker=dict(failure_class='annotation-gap', kind='missing-premise',
        vcs=[dict(name='v', parent=None, annotation_location='return')],
        message='first explanation', repair_boundary='C annotation'))
    paths['report'].write_text(json.dumps(report))
    paths['output'].write_text('An explicit VC gap used only by this lifecycle fixture.\n')
    assert cli(root, 'finalize-delivery', '--run', run.name,
               '--attempt', review['attempt_id'], '--owner', action['owner'])[0] == 0
    return run, state['annotation_owner'], report, paths


def test_rocq_retry_preserves_owner_reads_latest_report_and_is_idempotent(tmp_path):
    run, owner, report, paths = prepared_retry(tmp_path)
    report['blocker']['message'] = 'updated explanation'
    paths['report'].write_text(json.dumps(report))
    _, step = cli(tmp_path, 'step', '--run', run.name)
    action = step['next_actions'][0]
    args = ('retry-round', '--run', run.name, '--phase', action['phase'],
            '--reason', action['reason'], '--previous-attempt', action['previous_attempt'])
    code, result = cli(tmp_path, *args)
    assert code == 0 and result['status'] == 'prepared'
    state = controller_state._load_state(run)
    assert state['schema_version'] == 5
    assert state['annotation_owner'] == owner
    current = state['attempts'][state['current']['annotation']]
    assert current['attempt_id'] == 'c-annotation-r2'
    assert current['failed_vcs'][0]['name'] == 'v'
    assert current['failed_vcs'][0]['message'] == 'updated explanation'
    assert result['next_actions'][0]['owner'] == owner
    code, result = cli(tmp_path, *args)
    assert code == 0 and result['status'] == 'already-retried'
    assert controller_state._load_state(run)['current']['annotation'] == 'c-annotation-r2'
