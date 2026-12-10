"""Native snapshot paths and archival; diagnostics do not establish proofs."""
import importlib.util
import json
from pathlib import Path
import sys

import pytest

TOOLS = Path(__file__).resolve().parents[3] / 'Isabelle/CPredInterface/tools'
sys.path.insert(0, str(TOOLS))
import proof_diagnostics as diagnostics


def test_native_short_path_and_linux_long_path_are_unchanged():
    audit = Path('short')
    output = Path('reports')
    assert diagnostics.native_snapshot_output(output, audit, ['checkpoint_0001'], windows=True) == output
    long = Path(*(['long_component'] * 23))
    assert diagnostics.native_snapshot_output(long, audit, ['checkpoint_0001'], windows=False) == long
    assert diagnostics.native_snapshot_output(long, audit, ['checkpoint_0001'], windows=True) == audit / 'proof_snapshots'


def test_windows_limit_counts_utf16_units():
    output = Path('\U0001f600' * 110)
    assert len(str(output / 'checkpoint_0001.xml')) < 240
    assert diagnostics.native_snapshot_output(output, Path('short'), ['checkpoint_0001'], windows=True) == Path('short/proof_snapshots')


def test_too_long_native_temporary_path_is_an_explicit_error():
    path = Path(*(['long_component'] * 23))
    with pytest.raises(ValueError, match='shorter temporary directory'):
        diagnostics.native_snapshot_output(path, path, ['checkpoint_0001'], windows=True)


def relocated_fixture(tmp_path, monkeypatch):
    audit = tmp_path / 'audit'
    audit.mkdir()
    source = audit / 'Case.thy'
    source.write_text('theory Case imports Main begin\nlemma test: True\nproof -\nprint_state\nshow True by simp\nqed\nend\n', encoding='utf-8')
    output = tmp_path / 'reports' / 'deep'
    monkeypatch.setattr(diagnostics, 'native_snapshot_output', lambda output, audit, identities: audit / 'proof_snapshots')
    receipt = diagnostics.prepare([source], output, lambda path: path.as_posix())
    return receipt, audit, output


def test_prepare_keeps_report_location_and_uses_short_native_path(tmp_path, monkeypatch):
    receipt, audit, output = relocated_fixture(tmp_path, monkeypatch)
    helper = (audit / 'QCP_Proof_Diagnostics.thy').read_text(encoding='utf-8')
    assert receipt['directory'] == str(output)
    assert receipt['native_snapshot_directory'] == str(audit / 'proof_snapshots')
    assert (audit / 'proof_snapshots').is_dir()
    assert (audit / 'proof_snapshots').as_posix() in helper
    assert output.as_posix() not in helper
    assert json.loads((output / 'INPUTS.json').read_text())['native_snapshot_directory'] == receipt['native_snapshot_directory']


def test_collect_archives_native_snapshot_and_retains_identity(tmp_path, monkeypatch):
    receipt, audit, output = relocated_fixture(tmp_path, monkeypatch)
    snapshot = b'<snapshot identity="checkpoint_0001" source="Case.thy" active_proof="true" />'
    native = audit / 'proof_snapshots/checkpoint_0001.xml'
    native.write_bytes(snapshot)
    result = diagnostics.collect(receipt)
    assert result['status'] == 'available'
    assert (output / native.name).read_bytes() == snapshot
    native.unlink()
    assert diagnostics.collect(receipt)['status'] == 'available'


@pytest.mark.parametrize('body,expected', [(None, 'not-reached-or-export-failed'),
    (b'<snapshot identity="wrong" source="Case.thy" />', 'invalid-diagnostic'),
    (b'<invalid', 'invalid-diagnostic')])
def test_missing_or_wrong_snapshots_do_not_become_available(tmp_path, monkeypatch, body, expected):
    receipt, audit, output = relocated_fixture(tmp_path, monkeypatch)
    if body is not None:
        (audit / 'proof_snapshots/checkpoint_0001.xml').write_bytes(body)
    result = diagnostics.collect(receipt)
    assert result['status'] == 'partial'
    assert result['checkpoints'][0]['status'] == expected


def test_receipts_without_native_directory_remain_readable(tmp_path):
    output = tmp_path / 'old_receipt'
    output.mkdir()
    (output / 'checkpoint_0001.xml').write_text('<snapshot identity="checkpoint_0001" source="Case.thy" />', encoding='utf-8')
    receipt = dict(directory=str(output), checkpoints=[dict(identity='checkpoint_0001', source='Case.thy')])
    assert diagnostics.collect(receipt)['status'] == 'available'


def test_collect_retains_kernel_definition_schemas(tmp_path, monkeypatch):
    receipt, audit, output = relocated_fixture(tmp_path, monkeypatch)
    (audit / 'proof_snapshots/checkpoint_0001.xml').write_text(
        '<snapshot identity="checkpoint_0001" source="Case.thy">'
        '<constant_definitions scope="directly-observed-constants">'
        '<definition constant="Case.probe" name="Case.custom_equation" '
        'kind="global-definition-schema">'
        '<observed_type><Type name="HOL.bool"/></observed_type>'
        '<proposition><Const name="Pure.eq"/></proposition>'
        '<hypotheses/></definition></constant_definitions></snapshot>',
        encoding='utf-8')
    result = diagnostics.collect(receipt)
    assert result['purpose'] == 'read-only-proof-diagnostics-not-proof-acceptance'
    definitions = result['checkpoints'][0]['snapshot']['children'][0]
    assert definitions['attributes']['scope'] == 'directly-observed-constants'
    entry = definitions['children'][0]
    assert entry['attributes'] == {
        'constant': 'Case.probe', 'name': 'Case.custom_equation',
        'kind': 'global-definition-schema'}
    assert entry['children'][1]['children'][0]['attributes']['name'] == 'Pure.eq'
