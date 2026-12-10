"""Selected SimpleC builds must declare their dependencies without user components."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]


class BuildDependenciesTests(unittest.TestCase):
    def test_simplec_and_printer_include_monadlib(self):
        with tempfile.TemporaryDirectory(prefix='build-dependencies-') as temporary:
            directory=Path(temporary)
            isa=directory/'Isabelle'
            scripts=isa/'scripts'
            scripts.mkdir(parents=True)
            for name in ('Common','listlib','compcert_lib','sets','MaxMinLib','GraphLib',
                         'fixedpoints','auxlibs','SumLib','integration','MonadLib',
                         'tracelib','cdcllib','algorithms','unifysl','SeparationLogic',
                         'CPredInterface','proper_support','SeparationLogic/Support/ieee_support','MonadLib/Examples'):
                (isa/name).mkdir(parents=True,exist_ok=True)
            afp=directory/'AFP'
            (afp/'thys').mkdir(parents=True)
            calls=directory/'calls'
            env={**os.environ,'QCP_AFP_ROOT':str(afp),'AFP_TEST_ROOT':str(afp),
                 'BUILD_TEST_CALLS':str(calls)}
            windows=os.name=='nt'
            name='build-isabelle.ps1' if windows else 'build-isabelle.sh'
            shutil.copyfile(ROOT/'Isabelle/scripts'/name,scripts/name)
            if windows:
                (scripts/'setup-afp.ps1').write_text(
                    'param($Isabelle,$AfpRoot,$Archive,[switch]$NoRegister)\n'
                    'Write-Output $env:AFP_TEST_ROOT\n',encoding='utf-8')
                fake=directory/'isabelle.ps1'
                fake.write_text('[IO.File]::WriteAllText($env:BUILD_TEST_CALLS, '
                                '(ConvertTo-Json -InputObject @($args) -Compress))\nexit 0\n',encoding='utf-8')
            else:
                (scripts/'setup-afp.sh').write_text('printf "%s\\n" "$AFP_TEST_ROOT"\n',encoding='utf-8')
                fake=directory/'isabelle'
                fake.write_text('#!/bin/sh\nprintf "%s\\n" "$@" > "$BUILD_TEST_CALLS"\n',encoding='utf-8')
                fake.chmod(0o755)
                env['PATH']=str(directory)+os.pathsep+env['PATH']
            expected=(isa/'MonadLib').as_posix()
            if windows:expected='/cygdrive/'+expected[0].lower()+expected[2:]
            for session in ('SimpleC_SL','SimpleC_SL_Tests','SimpleC_IEEE_Support',
                            'SimpleC_Printer_Interface','SimpleC_Printer_Interface_Tests'):
                with self.subTest(session=session):
                    command=(['powershell.exe','-NoProfile','-ExecutionPolicy','RemoteSigned',
                              '-File',str(scripts/name),'-Session',session,'-Isabelle',str(fake)]
                             if windows else ['sh',str(scripts/name),'build',session])
                    result=subprocess.run(command,env=env,capture_output=True,text=True,timeout=30)
                    self.assertEqual(result.returncode,0,result.stdout+result.stderr)
                    args=(json.loads(calls.read_text(encoding='utf-8')) if windows
                          else calls.read_text(encoding='utf-8').splitlines())
                    self.assertIn(expected,args)
                    self.assertEqual(args[args.index(expected)-1],'-d')
                    self.assertIn(session,args)
                    ieee=(isa/'SeparationLogic/Support/ieee_support').as_posix()
                    if windows:ieee='/cygdrive/'+ieee[0].lower()+ieee[2:]
                    self.assertIn(ieee,args)
                    self.assertNotIn('compat/ieee_support',' '.join(args).replace('\\','/'))


if __name__=='__main__':
    unittest.main()
