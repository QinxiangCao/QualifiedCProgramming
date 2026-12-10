"""Exercise AFP setup registration without downloading AFP or starting a prover."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]


class AfpSetupTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='afp-setup-')
        self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name)
        self.scripts = self.directory / 'project/Isabelle/scripts'
        self.scripts.mkdir(parents=True)
        self.windows = os.name == 'nt'
        filename = 'setup-afp.ps1' if self.windows else 'setup-afp.sh'
        self.script = self.scripts / filename
        shutil.copyfile(ROOT / 'Isabelle/scripts' / filename, self.script)
        self.afp = self.directory / 'AFP with spaces'
        (self.afp / 'etc').mkdir(parents=True)
        (self.afp / 'thys/Word_Lib').mkdir(parents=True)
        (self.afp / 'etc/version').write_text('AFP_VERSION=test\n', encoding='utf-8')
        (self.afp / 'thys/ROOTS').write_text('Word_Lib\n', encoding='utf-8')
        theory = self.afp / 'thys/Word_Lib/ROOT'
        theory.write_text('session Word_Lib = HOL +\n', encoding='utf-8')
        lock = dict(afp_version='test', required_sessions=['Word_Lib'],
                    files={'thys/Word_Lib/ROOT': hashlib.sha256(theory.read_bytes()).hexdigest()})
        (self.scripts.parent / 'afp.lock.json').write_text(json.dumps(lock), encoding='utf-8')
        self.calls = self.directory / 'calls'
        self.env = {**os.environ, 'AFP_TEST_CALLS': str(self.calls), 'AFP_TEST_EXIT': '0'}
        self.fake = self.directory / ('isabelle.ps1' if self.windows else 'isabelle')
        if self.windows:
            self.fake.write_text(
                '[IO.File]::AppendAllText($env:AFP_TEST_CALLS, '
                '(ConvertTo-Json -InputObject @($args) -Compress) + "`n")\n'
                "Write-Output 'Registered test component'\n"
                'exit ([int]$env:AFP_TEST_EXIT)\n', encoding='utf-8')
        else:
            self.fake.write_text('#!/bin/sh\nprintf "%s\\n" "$@" > "$AFP_TEST_CALLS"\n'
                                 'echo "Registered test component"\n'
                                 'exit "$AFP_TEST_EXIT"\n', encoding='utf-8')
            self.fake.chmod(0o755)

    def run_setup(self, *, no_register=False, tool=None, root=None):
        if self.windows:
            command = ['powershell.exe', '-NoProfile', '-ExecutionPolicy', 'RemoteSigned',
                       '-File', str(self.script), '-AfpRoot', str(root or self.afp),
                       '-Isabelle', str(tool or self.fake)]
            if no_register:
                command += ['-NoRegister']
        else:
            command = ['sh', str(self.script), '--afp-root', str(root or self.afp),
                       '--isabelle', str(tool or self.fake)]
            if no_register:
                command += ['--no-register']
        return subprocess.run(command, env=self.env, capture_output=True, text=True,
                              encoding='utf-8', errors='replace', timeout=30)

    def arguments(self):
        text = self.calls.read_text(encoding='utf-8')
        return json.loads(text.splitlines()[-1]) if self.windows else text.splitlines()

    def test_registers_theory_directory_and_returns_installation_root(self):
        result = self.run_setup()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        expected = (self.afp / 'thys').as_posix()
        if self.windows:
            expected = '/cygdrive/' + expected[0].lower() + expected[2:]
        self.assertEqual(self.arguments(), ['components', '-u', expected])
        self.assertEqual(Path(result.stdout.strip().splitlines()[-1]), self.afp)
        if not self.windows:
            self.assertEqual(result.stdout.strip(), str(self.afp))

    def test_no_register_does_not_require_isabelle(self):
        result = self.run_setup(no_register=True, tool=self.directory / 'missing-isabelle')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertFalse(self.calls.exists())
        self.assertEqual(Path(result.stdout.strip().splitlines()[-1]), self.afp)

    def test_registration_failure_is_not_reported_as_success(self):
        self.env['AFP_TEST_EXIT'] = '7'
        result = self.run_setup()
        self.assertNotEqual(result.returncode, 0)
        self.assertTrue(self.calls.exists())

    def test_invalid_installation_is_rejected_before_registration(self):
        (self.afp / 'thys/Word_Lib/ROOT').write_text('changed\n', encoding='utf-8')
        result = self.run_setup()
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(self.calls.exists())

    def test_installation_argument_is_not_the_theory_subdirectory(self):
        result = self.run_setup(root=self.afp / 'thys')
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(self.calls.exists())


if __name__ == '__main__':
    unittest.main()
