"""Test public printer dispatch without requiring a compiler or Isabelle heap."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location("isabelle_generate", ROOT / "scripts/generate-isabelle.py")
ENTRY = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ENTRY)


class RootLauncherTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="isabelle launcher 中文 ")
        self.directory = Path(self.temp.name)

    def tearDown(self):
        self.temp.cleanup()

    def invoke(self, arguments):
        if sys.platform == "win32":
            launcher = ROOT / "run-example-isabelle-windows.cmd"
            quoted = " ".join('"' + value + '"' for value in arguments)
            command = f'cmd.exe /d /s /c ""{launcher}" {quoted}"'
        else:
            command = ["bash", str(ROOT / "run-example-isabelle-linux.sh"), *arguments]
        return subprocess.run(command, cwd=self.directory, capture_output=True,
                              encoding="utf-8", timeout=30,
                              env={**os.environ, "PYTHONUTF8": "1", "PYTHONDONTWRITEBYTECODE": "1"})

    def test_help_from_another_directory(self):
        result = self.invoke(["--help"])
        self.assertEqual(result.returncode, 0, result.stderr)
        for flag in ("--case", "--input", "--output", "--session", "--arch", "--endian"):
            self.assertIn(flag, result.stdout)

    def test_quoted_arguments_and_failure_exit_code(self):
        output = self.directory / "generated 目标 & proofs"
        case = "missing case 中文"
        result = self.invoke(["--case", case, "--output", str(output)])
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("Unknown case: " + case, result.stderr)
        self.assertNotIn("unrecognized arguments", result.stderr)
        self.assertFalse(output.exists())


class GenerationEntryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="printer 中文 ")
        self.directory = Path(self.temp.name)
        self.input = self.directory / "input case.c"
        self.input.write_text("void test(void) {}", encoding="utf-8")
        self.bin = self.directory / "bin tools"
        self.bin.mkdir()
        for name in ("symexec", "StrategyCheck"):
            (self.bin / (name + (".exe" if sys.platform == "win32" else ""))).touch()
        self.output = self.directory / "generated 目标"

    def tearDown(self):
        self.temp.cleanup()

    def invoke(self, extra=(), case=False):
        source = ["--case", "LLM_bench/Algorithms/bubble_sort"] if case else ["--input", str(self.input), "--session", "Public_Case"]
        return ENTRY.main([*source, "--output", str(self.output), "--binary-dir", str(self.bin), *extra])

    @staticmethod
    def supported():
        return subprocess.CompletedProcess([], 0, "--isabelle-output-dir --isabelle-session", "")

    def test_program_options_and_exit_code(self):
        with patch.object(ENTRY.subprocess, "run", side_effect=[self.supported(), subprocess.CompletedProcess([], 7)]) as run:
            self.assertEqual(self.invoke(["--arch", "64", "--endian", "little", "--extra-arg=--no-exec-info"]), 7)
        command = run.call_args.args[0]
        self.assertIn(str(self.input.resolve()), command)
        self.assertIn("--extra-arg=--no-exec-info", command)
        self.assertEqual(command[-2], "--symexec-command")
        self.assertEqual(run.call_args.kwargs["cwd"], ROOT)

    def test_registered_case_resolves_from_repository(self):
        with patch.object(ENTRY.subprocess, "run", side_effect=[self.supported(), subprocess.CompletedProcess([], 0)]) as run:
            self.assertEqual(self.invoke(case=True), 0)
        command = run.call_args.args[0]
        self.assertIn(str(ROOT / "QCP_examples/LLM_bench/Algorithms/bubble_sort/bubble_sort.c"), command)
        self.assertNotIn("--config", command)

    def test_explicit_type_reference_option(self):
        self.output.mkdir()  # Successful mocked generation owns this directory.
        with patch.object(ENTRY.subprocess, "run", side_effect=[self.supported(), subprocess.CompletedProcess([], 0)]) as run:
            self.assertEqual(self.invoke(["--explicit-types"]), 0)
        self.assertIn("--extra-arg=--isabelle-explicit-types", run.call_args.args[0])

    def test_strategy_generation_switch_is_explicit(self):
        self.output.mkdir()
        with patch.object(ENTRY.subprocess, "run", side_effect=[self.supported(), subprocess.CompletedProcess([], 0)]) as run:
            self.assertEqual(self.invoke(), 0)
        self.assertNotIn("--no-strategy-gen", run.call_args.args[0])
        with patch.object(ENTRY.subprocess, "run", side_effect=[self.supported(), subprocess.CompletedProcess([], 0)]) as run:
            self.assertEqual(self.invoke(["--no-strategy-gen"]), 0)
        self.assertIn("--no-strategy-gen", run.call_args.args[0])

    def test_strategy_dispatch(self):
        self.output.mkdir()
        self.input = self.directory / "rules.strategies"
        self.input.touch()
        with patch.object(ENTRY.subprocess, "run", side_effect=[self.supported(), subprocess.CompletedProcess([], 0)]) as run:
            self.assertEqual(self.invoke(), 0)
        self.assertIn("generate_package.py", run.call_args.args[0][2])
        self.assertEqual(run.call_args.args[0][3:5], ["--kind", "strategy"])
        self.assertEqual(run.call_args.args[0][-2], "--strategycheck-command")

    def test_old_binary_rejected_before_output(self):
        with patch.object(ENTRY.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "--lean-output-dir", "")):
            with self.assertRaises(SystemExit) as failure:
                self.invoke()
        self.assertEqual(failure.exception.code, 2)
        self.assertFalse(self.output.exists())

    def test_missing_binary_rejected_before_output(self):
        for path in self.bin.iterdir():
            path.unlink()
        with self.assertRaises(SystemExit):
            self.invoke()
        self.assertFalse(self.output.exists())

    def test_unknown_case_and_custom_session_required(self):
        for source in (["--case", "unknown"], ["--input", str(self.input)]):
            with self.subTest(source=source), self.assertRaises(SystemExit):
                ENTRY.main([*source, "--output", str(self.output)])
        self.assertFalse(self.output.exists())

    def test_platform_selection(self):
        for system, machine, expected in [("win32", "AMD64", "bin/windows"), ("linux", "x86_64", "bin/linux")]:
            with patch.object(ENTRY.sys, "platform", system), patch.object(ENTRY.platform, "machine", return_value=machine):
                self.assertEqual(ENTRY.binary_directory(), ROOT / expected)
        with patch.object(ENTRY.sys, "platform", "darwin"), self.assertRaises(ValueError):
            ENTRY.binary_directory()

    def test_checker_help_forwards_four_modes(self):
        run = subprocess.run([sys.executable, "-B", str(ROOT / "scripts/check-isabelle-generated.py"), "--help"],
                             cwd=self.directory, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("goals,templates,project,strict", run.stdout)


if __name__ == "__main__":
    unittest.main()
