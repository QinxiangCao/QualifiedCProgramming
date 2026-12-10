"""Validate byte-preserving copies of independently completed strategy packages."""
import hashlib
import json
from pathlib import Path, PureWindowsPath

from path_utils import fixed_path_under, target_files_for_strategy


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_relocated_owner(root, directory, owner, previous=None):
    root, directory = Path(root), Path(directory)
    if owner.get('format') != 2 or owner.get('kind') != 'relocated-completed-strategy':
        raise ValueError('invalid relocated strategy identity')
    run_id = owner.get('run_id')
    if not isinstance(run_id, str) or '/' in run_id or '\\' in run_id or run_id in {'.','..'}:
        raise ValueError('invalid relocated strategy run')
    state_path = fixed_path_under(root/'reports'/run_id/'controller_state.json', root, label='historical strategy state')
    if digest(state_path) != owner.get('state_sha256'):
        raise ValueError('relocated strategy historical state changed')
    state = json.loads(state_path.read_text(encoding='utf-8'))
    if previous is not None and state != previous:
        raise ValueError('relocated strategy owner mismatch')
    if state.get('phase') != 'done' or state.get('task_kind') != 'strategy' or state.get('backend') != 'isabelle':
        raise ValueError('relocated strategy has no completed independent task')
    target, options = state['target_files'], state['backend_options']
    expected = target_files_for_strategy(target['source_file'], state['case'])
    if directory.resolve() != (root/expected['formal_directory']).resolve():
        raise ValueError('relocated strategy destination differs from source ownership')
    if (owner.get('source') != target['source_file'] or owner.get('relocated_from') != target['formal_directory']
            or owner.get('version') != options['strategy_version']
            or any(owner.get(key) != options[key] for key in ('arch','endian','session'))):
        raise ValueError('relocated strategy source/version/profile mismatch')
    receipt_path = fixed_path_under(state_path.parent/'final-check/project-check.json', root, label='strategy receipt')
    if digest(receipt_path) != owner.get('receipt_sha256'):
        raise ValueError('relocated strategy receipt changed')
    receipt = json.loads(receipt_path.read_text(encoding='utf-8'))
    if receipt.get('mode') != 'strict' or receipt.get('returncode') != 0 or receipt.get('status') != 'strictly-proved':
        raise ValueError('relocated strategy lacks strict completion evidence')
    baseline = owner.get('files_sha256', {})
    if not baseline or not receipt.get('input_sha256'):
        raise ValueError('missing relocated strategy input hashes')
    for name, expected_hash in baseline.items():
        path = fixed_path_under(directory/name, directory, label='relocated strategy file')
        if name in ('GENERATION_TOOL.json', 'ISABELLE_FILES.tsv', 'ISABELLE_GOALS.tsv') and not path.exists():
            continue
        if digest(path) != expected_hash:
            raise ValueError('relocated strategy file changed: '+name)
    for name, expected_hash in receipt['input_sha256'].items():
        if baseline.get(name) != expected_hash:
            raise ValueError('relocated strategy differs from accepted proof input: '+name)
    return expected


def case_strategy_directories(root, directory):
    """Directory discovery only; the checker still verifies goals and proofs."""
    root, directory = Path(root), Path(directory)
    sidecar = directory/'STRATEGY_DEPENDENCIES.json'
    if not sidecar.is_file():
        return []
    sidecar = fixed_path_under(sidecar, root, label='case strategy paths')
    record = json.loads(sidecar.read_text(encoding='utf-8'))
    result = []
    for name in record.get('check_directories', []):
        path = fixed_path_under(root/name, root, label='strategy directory')
        from isabelle_backend.tooling import annotation_tools
        owner = annotation_tools().strategy_task_record(root, path)
        if owner is None:
            raise ValueError('unregistered strategy directory')
        if owner.get('format') == 2:
            validate_relocated_owner(root, path, owner)
        elif owner.get('format') != 1 or owner.get('layout') != 'source-tree-v1':
            raise ValueError('unregistered strategy directory')
        else:
            source = owner.get('source', '')
            expected = target_files_for_strategy(source, Path(source).stem)
            if path.resolve() != (root/expected['formal_directory']).resolve():
                raise ValueError('strategy directory differs from source ownership')
        if owner.get('source') not in record.get('strategy_sources', []):
            raise ValueError('case strategy source identity mismatch')
        if not (path/'ROOT').is_file():
            raise ValueError('missing strategy session ROOT')
        result.append(path)
    if not result:
        raise ValueError('empty registered case strategy paths')
    return result
