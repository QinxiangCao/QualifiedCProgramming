"""Mathematical session discovery is distinct from strategy-correctness dependencies."""
import json
from pathlib import Path
import pytest

from test_isabelle_library_sessions import ancestor_case
from isabelle_backend import tooling as tooling
def package(tmp_path):
    directory = tmp_path / 'package'
    directory.mkdir()
    (directory / 'ROOT').write_text('session QCP_case = HOL +\n theories Main\n')
    return directory, tmp_path / 'result.json'


def test_strategy_package_discovers_current_mathematical_ancestor(tmp_path, monkeypatch):
    _, state, parent, _, _, _ = ancestor_case(tmp_path, monkeypatch)
    directory, report = package(tmp_path)
    def run_check(state, argv, **kw):
        assert '--directory' in argv
        assert str(parent) in argv
        report.write_text(json.dumps({'status': 'passed'}))
        return {'status': 'passed'}
    monkeypatch.setattr(tooling, 'run_check', run_check)
    result = tooling.check_package(state, directory, mode='goals', report=report)
    assert result['status'] == 'passed'
    assert result['mathematical_ancestors'][0]['run_id'] == 'sll-done'
    assert str(parent / 'ROOT') in result['mathematical_ancestor_input_sha256']
    assert state.get('strategy_dependencies') is None


def test_managed_template_dependency_does_not_require_proof_completion(tmp_path, monkeypatch):
    _, state, parent, child, _, _ = ancestor_case(tmp_path, monkeypatch)
    child['phase'] = 'vc-proving'
    state['strategy_dependencies'] = [{'identity': 'sll', 'run_id': 'sll-done', 'version': 'current'}]
    directory, report = package(tmp_path)
    def run_check(state, argv, **kw):
        assert argv.count(str(parent)) == 1
        report.write_text('{}')
        return {'status': 'passed'}
    monkeypatch.setattr(tooling, 'run_check', run_check)
    result = tooling.check_package(state, directory, mode='templates', report=report)
    assert result['status'] == 'passed'
    assert result['mathematical_ancestors'] == []


def test_strict_managed_dependency_still_requires_independent_completion(tmp_path, monkeypatch):
    _, state, parent, child, _, _ = ancestor_case(tmp_path, monkeypatch)
    child['phase'] = 'vc-proving'
    state['strategy_dependencies'] = [{'identity': 'sll', 'run_id': 'sll-done', 'version': 'current'}]
    directory, report = package(tmp_path)
    monkeypatch.setattr(tooling, 'run_check', lambda *a, **kw: pytest.fail('must reject before build'))
    with pytest.raises(ValueError, match='independently complete'):
        tooling.check_package(state, directory, mode='strict', report=report)


@pytest.mark.parametrize('change', ['root', 'version'])
def test_package_mathematical_ancestor_is_rechecked(tmp_path, monkeypatch, change):
    _, state, parent, _, errors, _ = ancestor_case(tmp_path, monkeypatch)
    directory, report = package(tmp_path)
    def run_check(*a, **kw):
        if change == 'root':
            (parent / 'ROOT').write_text('changed during build')
        else:
            errors.append('new-version')
        report.write_text('{}')
        return {'status': 'passed'}
    monkeypatch.setattr(tooling, 'run_check', run_check)
    assert tooling.check_package(state, directory, mode='goals', report=report)['status'] == 'failed'


def test_missing_mathematical_ancestor_is_not_replaced_by_a_template(tmp_path, monkeypatch):
    _, state, parent, child, _, _ = ancestor_case(tmp_path, monkeypatch)
    child['phase'] = 'vc-proving'
    directory, report = package(tmp_path)
    monkeypatch.setattr(tooling, 'run_check', lambda *a, **kw: pytest.fail('must reject before build'))
    result = tooling.check_package(state, directory, mode='goals', report=report)
    assert result['status'] == 'failed'
    assert 'not complete' in result['errors'][0]


def test_unrelated_task_registration_is_not_a_package_input_change(tmp_path, monkeypatch):
    _, state, parent, _, _, _ = ancestor_case(tmp_path, monkeypatch)
    directory, report = package(tmp_path)
    def run_check(*a, **kw):
        (tmp_path / '.tmp/isabelle-strategy-tasks.json').write_text(
            json.dumps({'current': 'sll-done', 'other': 'other-run'}))
        report.write_text('{}')
        return {'status': 'passed'}
    monkeypatch.setattr(tooling, 'run_check', run_check)
    assert tooling.check_package(state, directory, mode='goals', report=report)['status'] == 'passed'
