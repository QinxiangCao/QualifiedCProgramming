"""Program and strategy generation share options without changing native calls."""
import hashlib
import importlib.util
import json
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import sys

import pytest

ROOT = Path(__file__).resolve().parents[3]
TOOLS = ROOT / 'Isabelle/CPredInterface/tools'
sys.path.insert(0, str(TOOLS))
spec = importlib.util.spec_from_file_location('generate_package', TOOLS / 'generate_package.py')
generator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(generator)


@pytest.mark.parametrize('kind', ['program', 'strategy'])
@pytest.mark.parametrize('arch,endian', [('32', 'big'), ('64', 'little')])
def test_native_arguments_and_package_inspection(tmp_path, kind, arch, endian):
    source = tmp_path / ('case.c' if kind == 'program' else 'case-rules.strategies')
    source.touch()
    output = tmp_path / 'output'
    command = '--symexec-command' if kind == 'program' else '--strategycheck-command'
    arguments = ['--kind', kind, '--input', str(source), '--output', str(output),
                 '--session', 'Case', '--arch', arch, '--endian', endian,
                 '--include', str(tmp_path), '--extra-arg=--extra',
                 '--backup-overwrite', '--explicit-types', command, 'native']
    common = ['native', '--input-file='+str(source.resolve()),
              '--isabelle-output-dir='+str(output.resolve()), '--isabelle-session=Case',
              '--arch='+arch, '--endian='+endian]
    if kind == 'program':
        common += ['--goal-file='+str(output/'case_goal.thy'),
                   '--proof-auto-file='+str(output/'case_proof_auto.thy'),
                   '--proof-manual-file='+str(output/'case_proof_manual.thy')]
    flags = ['--gen-and-backup', '--isabelle-explicit-types']
    includes = ['-I'+str(tmp_path.resolve()), '--extra']
    expected = common + (includes+flags if kind == 'strategy' else flags+includes)
    def native_call(_command):
        # The ownership pass reads the native manifests before inspect().
        output.mkdir(exist_ok=True)
        (output / 'ROOT').write_text(
            'session Case = SimpleC_Printer_Interface +\n  theories case_c_program\n', encoding='utf-8')
        (output / 'case_c_program.thy').write_text(
            'theory case_c_program imports Main begin\nend\n', encoding='utf-8')
        (output / 'ISABELLE_GOALS.tsv').write_text(
            'interface_version\t6\ninput_mode\tsource-annotations\n'
            f'input\t{source.resolve()}\ninput_sha256\t{hashlib.sha256(source.read_bytes()).hexdigest()}\n',
            encoding='utf-8')
        (output / 'ISABELLE_FILES.tsv').write_text(''.join(
            f'{name}\t{hashlib.sha256((output / name).read_bytes()).hexdigest()}\n'
            for name in ('ROOT', 'ISABELLE_GOALS.tsv', 'case_c_program.thy')), encoding='utf-8')
        return SimpleNamespace(returncode=0)

    with patch.object(generator.subprocess, 'run', side_effect=native_call) as run, \
         patch.object(generator, 'inspect', return_value=(None,None,None,[],None,'QCP32BE')) as inspect, \
         patch.object(generator, 'finalize_generated_imports') as finalize:
        assert generator.main(arguments) == 0
        run.assert_called_once_with(expected)
        inspect.assert_called_once_with(output.resolve())
        finalize.assert_called_once_with(output.resolve())
        receipt = json.loads((output / 'HEADER_OWNERSHIP.json').read_text(encoding='utf-8'))
        assert receipt['session'] == 'Case' and receipt['headers'] == []
        assert receipt['root_sha256'] == hashlib.sha256((output / 'ROOT').read_bytes()).hexdigest()
        assert receipt['generated_definitions'] == {
            'case_c_program.thy': hashlib.sha256((output / 'case_c_program.thy').read_bytes()).hexdigest()}


def test_disabled_strategy_does_not_inspect_or_create_package(tmp_path):
    source=tmp_path/'rules.strategies'
    source.touch()
    output=tmp_path/'output'
    with patch.object(generator.subprocess, 'run', return_value=SimpleNamespace(returncode=0)), \
         patch.object(generator, 'inspect') as inspect:
        assert generator.main(['--kind','strategy','--input',str(source),'--output',str(output),
                               '--session','Rules','--no-strategy-gen','--strategycheck-command','native']) == 0
        inspect.assert_not_called()
    assert not output.exists()
