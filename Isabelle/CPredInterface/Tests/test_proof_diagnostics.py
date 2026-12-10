"""Diagnostic instrumentation preserves source commands and never accepts proofs."""
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from proof_diagnostics import checkpoints, instrument, prepare, collect, ml_string


def test_only_lexical_commands_are_instrumented():
    text = ('theory T imports Main begin\n'
            '(* print_state (* print_state *) *)\n'
            'text \\<open>print_state\\<close>\n'
            'lemma x: "True"\n print_state (latex)\n by simp\nend\n')
    points = checkpoints(text, 'T.thy')
    assert len(points) == 1
    points[0]['identity'] = 'checkpoint_0001'
    changed = instrument(text, points)
    assert changed.count('qcp_print_state') == 1
    assert 'print_state (latex)' in changed
    assert '(* print_state (* print_state *) *)' in changed
    assert '"True"' in changed and 'by simp' in changed
    assert 'imports QCP_Proof_Diagnostics' in changed


def test_prepare_and_partial_snapshots_survive_failure(tmp_path):
    audit = tmp_path / 'audit'; audit.mkdir()
    source = audit / 'T.thy'
    source.write_text('theory T imports Main begin\nprint_state\nprint_state\nend', encoding='utf-8')
    output = tmp_path / 'snapshots'
    receipt = prepare([source], output, lambda p: p.as_posix())
    first = receipt['checkpoints'][0]
    ET.ElementTree(ET.Element('snapshot', identity=first['identity'], source='T.thy')).write(
        output / (first['identity'] + '.xml'), encoding='utf-8')
    result = collect(receipt)
    assert result['status'] == 'partial'
    assert [p['status'] for p in result['checkpoints']] == ['available', 'not-reached-or-export-failed']
    assert (output / 'INPUTS.json').is_file() and (output / 'DIAGNOSTICS.json').is_file()
    assert 'not-proof-acceptance' in result['purpose']


def test_support_collision_fails_without_overwrite(tmp_path):
    source = tmp_path / 'T.thy'
    source.write_text('theory T imports Main begin print_state end', encoding='utf-8')
    support = tmp_path / 'QCP_Proof_Diagnostics.thy'; support.write_text('user content', encoding='utf-8')
    with pytest.raises(ValueError, match='collides'):
        prepare([source], tmp_path / 'result', str)
    assert support.read_text() == 'user content'
    assert 'qcp_print_state' not in source.read_text()


def test_ml_string_rejects_control_characters():
    with pytest.raises(ValueError):
        ml_string('directory\nML')
    assert ml_string('path/"quoted"') == '"path/\\"quoted\\""'
