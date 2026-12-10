"""Program and strategy generation share options without changing native calls."""
import importlib.util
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
    with patch.object(generator.subprocess, 'run', return_value=SimpleNamespace(returncode=0)) as run, \
         patch.object(generator, 'inspect', return_value=(None,None,None,[],None,'QCP32BE')) as inspect, \
         patch.object(generator, 'finalize_generated_imports') as finalize:
        assert generator.main(arguments) == 0
        run.assert_called_once_with(expected)
        inspect.assert_called_once_with(output.resolve())
        finalize.assert_called_once_with(output.resolve())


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
