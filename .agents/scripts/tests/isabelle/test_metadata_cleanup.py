import json
from pathlib import Path
import sys

import pytest

SCRIPTS = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(SCRIPTS / name) for name in ('verification-orchestrator', 'vc-proving')]
sys.path.insert(0, str(SCRIPTS.parents[1] / 'Isabelle/CPredInterface/tools'))
from isabelle_backend.metadata_cleanup import NAMES, OPTIONAL_NAMES, cleanup, recover
from package_replay import snapshot, materialize, register, verify_inputs, canonical_path, reset


@pytest.fixture(autouse=True)
def isolated_replay_views():
    reset()
    yield
    reset()


def fixture(tmp_path):
    package = tmp_path / 'package'
    package.mkdir()
    for name in NAMES:
        (package / name).write_text(name)
    (package / 'proof.thy').write_text('theory proof imports Main begin end')
    return package, dict(main_root=str(tmp_path), report_root=str(tmp_path / 'reports/run'),
                         run_id='run', generation=1, phase='done', target_files={'formal_directory': 'package'})


def test_archive_delete_and_repeat(tmp_path):
    package, state = fixture(tmp_path)
    before = snapshot(package)
    assert cleanup(state, before, {'status': 'passed'}) == list(NAMES)
    assert not any((package / name).exists() for name in NAMES)
    assert (package / 'proof.thy').read_text().startswith('theory proof')
    assert cleanup(state, snapshot(package), {'status': 'passed'}) == []
    recover(state, force=True)
    assert snapshot(package) == before


@pytest.mark.parametrize('optional', [OPTIONAL_NAMES[:1], OPTIONAL_NAMES[1:], OPTIONAL_NAMES])
def test_support_receipts_are_archived_and_recovered(tmp_path, optional):
    package, state = fixture(tmp_path)
    for name in optional:
        (package/name).write_text('[]')
    before = snapshot(package)
    assert cleanup(state, before, {'status':'passed'}) == list(NAMES) + list(optional)
    assert all(not (package/name).exists() for name in (*NAMES,*optional))
    assert cleanup(state,snapshot(package),{'status':'passed'}) == []
    recover(state,force=True)
    assert snapshot(package)==before


def test_support_receipt_delete_failure_restores_every_metadata_file(tmp_path,monkeypatch):
    package,state=fixture(tmp_path)
    name=OPTIONAL_NAMES[1]
    (package/name).write_text('[]')
    before=snapshot(package)
    original=Path.unlink
    def fail(path,*args,**kwargs):
        if path==package/name:raise OSError('support cleanup interrupted')
        return original(path,*args,**kwargs)
    monkeypatch.setattr(Path,'unlink',fail)
    with pytest.raises(OSError):cleanup(state,before,{'status':'passed'})
    assert snapshot(package)==before


def test_failed_check_or_edited_package_cannot_clean(tmp_path):
    package, state = fixture(tmp_path)
    before = snapshot(package)
    with pytest.raises(ValueError):
        cleanup(state, before, {'status': 'failed'})
    (package / 'proof.thy').write_text('edited')
    with pytest.raises(ValueError):
        cleanup(state, before, {'status': 'passed'})
    assert all((package / name).is_file() for name in NAMES)


def test_partial_delete_is_restored(tmp_path, monkeypatch):
    package, state = fixture(tmp_path)
    before = snapshot(package)
    original = Path.unlink
    def fail(path, *args, **kwargs):
        if path == package / NAMES[1]:
            raise OSError('injected delete failure')
        return original(path, *args, **kwargs)
    monkeypatch.setattr(Path, 'unlink', fail)
    with pytest.raises(OSError):
        cleanup(state, before, {'status': 'passed'})
    assert snapshot(package) == before


def test_interrupted_cleanup_and_conflicting_edit(tmp_path):
    package, state = fixture(tmp_path)
    cleanup(state, snapshot(package), {'status': 'passed'})
    receipt = tmp_path / 'reports/run/final-check/generated-metadata/cleanup.json'
    record = json.loads(receipt.read_text())
    record['status'] = 'prepared'
    receipt.write_text(json.dumps(record))
    recover(state)
    assert all((package / name).is_file() for name in NAMES)
    (package / NAMES[0]).write_text('external edit')
    with pytest.raises(ValueError):
        recover(state, force=True)
    assert (package / NAMES[0]).read_text() == 'external edit'


def test_replay_never_replaces_published_proof(tmp_path):
    package = tmp_path / 'package'
    package.mkdir()
    for name, text in [('case_goal.thy', 'goal'), ('case_goal_check.thy', 'check'), ('ROOT', 'root'), ('case_proof_manual.thy', 'proved')]:
        (package / name).write_text(text)
    def generate(output):
        for name in ('case_goal.thy', 'case_goal_check.thy', 'ROOT'):
            (output / name).write_bytes((package / name).read_bytes())
        (output / 'case_proof_manual.thy').write_text('sorry')
        (output / 'ISABELLE_FILES.tsv').write_text('case_goal.thy\t' + '0'*64 + '\nROOT\t' + '0'*64 + '\n')
        (output / 'ISABELLE_GOALS.tsv').write_text('roles')
        (output / 'GENERATION_TOOL.json').write_text('{}')
    register(package, generate)
    view = materialize(package)
    assert (view / 'case_proof_manual.thy').read_text() == 'proved'
    assert not (package / 'ISABELLE_GOALS.tsv').exists()
    assert canonical_path(view / 'case_goal.thy') == str(package / 'case_goal.thy')
    verify_inputs()
    (package / 'case_proof_manual.thy').write_text('changed')
    with pytest.raises(ValueError):
        materialize(package)


def test_replay_without_source_fails(tmp_path):
    with pytest.raises(ValueError, match='input-source'):
        materialize(tmp_path)


def test_completed_receipt_cannot_hide_proof_edit(tmp_path):
    package, state = fixture(tmp_path)
    cleanup(state, snapshot(package), {'status': 'passed'})
    (package / 'proof.thy').write_text('changed after cleanup')
    with pytest.raises(ValueError, match='different package bytes'):
        cleanup(state, snapshot(package), {'status': 'passed'})


def test_recovery_rejects_corrupt_backup(tmp_path):
    package, state = fixture(tmp_path)
    cleanup(state, snapshot(package), {'status': 'passed'})
    archive = tmp_path / 'reports/run/final-check/generated-metadata'
    (archive / NAMES[0]).write_text('corrupt')
    with pytest.raises(ValueError, match='backup changed'):
        recover(state, force=True)
    assert not any((package / name).exists() for name in NAMES)


def test_replay_cache_identity_is_independent_of_temporary_path(tmp_path):
    from strategy_heap_cache import cache_key
    package = tmp_path / 'package'
    package.mkdir()
    for name in ('case_goal.thy', 'case_goal_check.thy', 'ROOT'):
        (package / name).write_text(name)
    def generate(output):
        for name in ('case_goal.thy', 'case_goal_check.thy', 'ROOT'):
            (output / name).write_bytes((package / name).read_bytes())
        (output / NAMES[1]).write_text('case_goal.thy\t0\nROOT\t0\n')
        (output / NAMES[0]).write_text('roles')
        (output / NAMES[2]).write_text('{}')
    register(package, generate)
    first = materialize(package)
    first_key = cache_key({str(first / 'case_goal.thy'): 'hash'}, {}, ['isabelle'], 'QCP32BE')
    reset()
    second = materialize(package)
    assert first != second
    assert first_key == cache_key({str(second / 'case_goal.thy'): 'hash'}, {}, ['isabelle'], 'QCP32BE')
    assert first_key != cache_key({str(second / 'case_goal.thy'): 'edited'}, {}, ['isabelle'], 'QCP32BE')
