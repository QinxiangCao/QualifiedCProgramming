"""Instrument copied diagnostic commands; snapshots never establish acceptance."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import xml.etree.ElementTree as ET

from proof_manifest import tokens, text_declarations


THEORY = "QCP_Proof_Diagnostics"


def ml_string(value):
    # Isabelle paths use /; reject control characters rather than interpolating ML.
    if any(ord(c) < 32 for c in value):
        raise ValueError("control character in diagnostic path")
    return '"' + value.replace('\\', '\\\\').replace('"', '\\"') + '"'


def checkpoints(text, source):
    return [{"identity": "", "source": source, "offset": start,
             "offset_unit": "decoded-text-codepoint",
             "line": text.count('\n', 0, start) + 1, "end": end}
            for word, start, end in tokens(text) if word == "print_state"]


def instrument(text, points):
    if not points:
        return text
    for point in reversed(points):
        at = point['offset']
        command = ('qcp_print_state ' + ml_string(point['identity']) + ' ' + ml_string(point['source'])
                   + ' ' + str(point['line']) + ' ' + str(at) + '\n')
        text = text[:at] + command + text[at:]
    imports = next(end for word, _, end in tokens(text) if word == 'imports')
    return text[:imports] + ' ' + THEORY + ' ' + text[imports:]


def native_snapshot_output(output, audit, identities, *, windows=None):
    """Poly/ML Windows file IO does not inherit Python's long-path support."""
    windows = os.name == 'nt' if windows is None else windows
    def fits(directory):
        return all(len(str(directory / (identity + '.xml')).encode('utf-16-le')) // 2 < 240
                   for identity in identities)
    if not windows or fits(output):
        return output
    shortened = audit / 'proof_snapshots'
    if not fits(shortened):
        raise ValueError('native diagnostic path is too long; use a shorter temporary directory')
    return shortened


def prepare(sources, output, isabelle_path):
    output = Path(output).absolute()
    for part in (output, *output.parents):
        if part.is_symlink() or part.is_junction():
            raise ValueError('diagnostic output must not contain a link')
    points, per_file = [], {}
    for source in sorted(sources):
        text = source.read_text(encoding='utf-8')
        found = checkpoints(text, source.name)
        declarations = text_declarations(text) if found else []
        for point in found:
            point['identity'] = 'checkpoint_' + str(len(points) + 1).zfill(4)
            point['source_sha256'] = hashlib.sha256(source.read_bytes()).hexdigest()
            enclosing = next((d for d in declarations if d['start'] <= point['offset'] < d['end']), None)
            if enclosing:
                propositions = [t[1:-1] for t in enclosing['header'] if t.startswith('"')]
                if len(propositions) == 1:
                    match = re.match(r'(vc\.[A-Za-z][\w\']*)\b', propositions[0])
                    if match:
                        point.update(proof_declaration=enclosing['name'], witness_name=match[1],
                                     witness_statement=propositions[0])
            points.append(point)
        if found:
            per_file[source] = (text, found)
    if not points:
        return None
    audit = sources[0].parent
    helper = audit / (THEORY + '.thy')
    ml_copy = audit / 'proof_diagnostics.ML'
    if helper.exists() or ml_copy.exists():
        raise ValueError('diagnostic support name collides with a package input')
    if output.is_symlink() or output.is_junction():
        raise ValueError('diagnostic output must not be a link')
    native_output = native_snapshot_output(output, audit, [p['identity'] for p in points])
    for part in (native_output, *native_output.parents):
        if part.is_symlink() or part.is_junction():
            raise ValueError('native diagnostic output must not contain a link')
    output.mkdir(parents=True, exist_ok=False)
    if native_output != output:
        native_output.mkdir(exist_ok=False)
    implementation = Path(__file__).with_suffix('.ML.in')
    shutil.copy2(implementation, ml_copy)
    witness_rows = ', '.join('(' + ml_string(p['identity']) + ', (' +
        ', '.join(ml_string(p[k]) for k in ('proof_declaration', 'witness_name', 'witness_statement')) + '))'
        for p in points if 'witness_name' in p)
    helper.write_text('theory ' + THEORY + ' imports Pure\n'
                     'keywords "qcp_print_state" :: diag\nbegin\n'
                     'ML_file "proof_diagnostics.ML"\n'
                     'ML \\<open>QCP_Proof_Diagnostics.directory := Path.explode '
                     + ml_string(isabelle_path(native_output)) + ';\n'
                     'QCP_Proof_Diagnostics.witnesses := [' + witness_rows + '];\\<close>\nend\n', encoding='utf-8')
    for source, (text, found) in per_file.items():
        source.write_text(instrument(text, found), encoding='utf-8')
    receipt = {"purpose": "read-only-proof-diagnostics-not-proof-acceptance",
               "checkpoints": points, "directory": str(output),
               "native_snapshot_directory": str(native_output),
               "implementation_sha256": hashlib.sha256(implementation.read_bytes()).hexdigest()}
    (output / 'INPUTS.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
    return receipt


def xml_value(element):
    return {"tag": element.tag, "attributes": dict(element.attrib),
            "text": element.text or '', "children": [xml_value(child) for child in element]}


def collect(receipt):
    if receipt is None:
        return None
    output = Path(receipt['directory'])
    native_output = Path(receipt.get('native_snapshot_directory', output))
    records = []
    for point in receipt['checkpoints']:
        record = dict(point)
        path = output / (point['identity'] + '.xml')
        exported = native_output / path.name
        if native_output != output and exported.is_file():
            try:
                if exported.is_symlink() or exported.is_junction() or path.is_symlink() or path.is_junction():
                    raise ValueError('diagnostic snapshot must not be a link')
                shutil.copy2(exported, path)
            except (OSError, ValueError) as error:
                record.update(status='invalid-diagnostic', error=str(error))
                records.append(record)
                continue
        if not path.is_file():
            record['status'] = 'not-reached-or-export-failed'
        else:
            try:
                snapshot = ET.parse(path).getroot()
                if snapshot.attrib.get('identity') != point['identity'] or snapshot.attrib.get('source') != point['source']:
                    raise ValueError('snapshot identity differs from checkpoint')
                record.update(status='available', snapshot=xml_value(snapshot))
            except (ET.ParseError, ValueError, OSError) as error:
                record.update(status='invalid-diagnostic', error=str(error))
        records.append(record)
    result = {**receipt, "checkpoints": records, "status":
              'available' if all(r['status'] == 'available' for r in records) else 'partial'}
    (output / 'DIAGNOSTICS.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    return result
