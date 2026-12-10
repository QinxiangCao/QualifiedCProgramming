"""Archive and remove only completed-package generation metadata."""
import json
from pathlib import Path

from atomic_file import atomic_write_bytes, atomic_write_text
from path_utils import fixed_path_under

NAMES = ('ISABELLE_GOALS.tsv', 'ISABELLE_FILES.tsv', 'GENERATION_TOOL.json')
OPTIONAL_NAMES = ('SUPPORT_INPUTS.json', 'LIBRARY_SUPPORT_INPUTS.json', 'STRATEGY_TASK.json')


def recorded_names(record):
    names = record.get('names', [])
    if (not isinstance(names, list) or len(names) != len(set(names))
            or not set(NAMES) <= set(names) or not set(names) <= set(NAMES + OPTIONAL_NAMES)):
        raise ValueError('invalid metadata cleanup file set')
    return names


def paths(state):
    root = Path(state['main_root'])
    package = fixed_path_under(root / state['target_files']['formal_directory'], root, label='completed package')
    archive = fixed_path_under(Path(state['report_root']) / 'final-check/generated-metadata', root, label='metadata archive')
    return package, archive


def register_strategy_archive(state, package, archive, record):
    if 'STRATEGY_TASK.json' not in record['names']:
        return
    from package_paths import strategy_publication_index, digest
    root = Path(state['main_root']).resolve()
    marker = archive / 'STRATEGY_TASK.json'
    if digest(marker) != record['package']['STRATEGY_TASK.json']:
        raise ValueError('strategy identity archive changed before registration')
    pointer = dict(format=1, formal_directory=package.relative_to(root).as_posix(),
                   run_id=state['run_id'], archive=marker.relative_to(root).as_posix(), sha256=digest(marker))
    destination = strategy_publication_index(root, package)
    fixed_path_under(destination, root, label='strategy publication registration')
    atomic_write_text(destination, json.dumps(pointer, indent=2) + '\n')


def recover(state, *, force=False):
    package, archive = paths(state)
    receipt = fixed_path_under(archive / 'cleanup.json', archive, label='metadata cleanup record')
    if not receipt.is_file():
        return
    record = json.loads(receipt.read_text(encoding='utf-8'))
    names = recorded_names(record)
    if record.get('run_id') != state['run_id']:
        raise ValueError('metadata recovery identity differs')
    if not force and record['status'] != 'prepared' and state['phase'] == 'done':
        return
    import hashlib
    for name in names:
        source = fixed_path_under(archive / name, archive, label='metadata backup')
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != record['package'][name]:
            raise ValueError('metadata backup changed: ' + name)
        destination = fixed_path_under(package / name, package, label='metadata recovery')
        if destination.exists() and destination.read_bytes() != data:
            raise ValueError('metadata recovery conflicts with external edit: ' + name)
    for name in names:
        atomic_write_bytes(package / name, (archive / name).read_bytes())
    record['status'] = 'restored'
    atomic_write_text(receipt, json.dumps(record, indent=2) + '\n')


def cleanup(state, expected, checked):
    from isabelle_backend.tooling import annotation_tools
    annotation_tools()
    from package_replay import snapshot
    if checked.get('status') != 'passed':
        raise ValueError('metadata cleanup requires a successful completion check')
    package, archive = paths(state)
    if snapshot(package) != expected:
        raise ValueError('package changed after completion check')
    receipt = fixed_path_under(archive / 'cleanup.json', archive, label='metadata cleanup record')
    if receipt.exists():
        record = json.loads(receipt.read_text(encoding='utf-8'))
        recorded_names(record)
        if (record.get('run_id') == state['run_id'] and record.get('status') == 'committed'
                and {key: value for key, value in record['package'].items() if key not in record['names']} == expected):
            register_strategy_archive(state, package, archive, record)
            return []
        if record.get('package') != expected or record.get('run_id') != state['run_id']:
            raise ValueError('metadata archive belongs to different package bytes')
    if not all(name in expected for name in NAMES):
        raise ValueError('incomplete metadata has no matching committed cleanup record')
    names = list(NAMES) + [name for name in OPTIONAL_NAMES if name in expected]
    archive.mkdir(parents=True, exist_ok=True)
    for name in names:
        source = fixed_path_under(package / name, package, label='generated metadata')
        destination = fixed_path_under(archive / name, archive, label='metadata backup')
        data = source.read_bytes()
        if destination.exists() and destination.read_bytes() != data:
            raise ValueError('existing metadata backup differs')
        atomic_write_bytes(destination, data)
        if destination.read_bytes() != data:
            raise ValueError('metadata archive readback failed')
    record = dict(format=1, run_id=state['run_id'], generation=state['generation'],
                  names=names, package=expected, status='prepared', check=checked.get('evidence', {}))
    atomic_write_text(receipt, json.dumps(record, indent=2) + '\n')
    try:
        if snapshot(package) != expected:
            raise ValueError('package changed before metadata deletion')
        for name in names:
            fixed_path_under(package / name, package, label='generated metadata').unlink()
        record['status'] = 'committed'
        atomic_write_text(receipt, json.dumps(record, indent=2) + '\n')
        register_strategy_archive(state, package, archive, record)
    except BaseException:
        recover(state, force=True)
        raise
    return names
