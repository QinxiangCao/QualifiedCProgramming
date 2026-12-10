"""Run the existing generated-package checker without changing its acceptance modes."""
from pathlib import Path
import shutil
import subprocess
import sys

if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    tool = root / "Isabelle/CPredInterface/tools/check_generated.py"
    arguments = sys.argv[1:]
    # Explicit directories retain caller control; otherwise use recorded case paths.
    if arguments and not arguments[0].startswith('-') and not any(a == '--directory' or a.startswith('--directory=') for a in arguments):
        sys.path.insert(0, str(tool.parent))
        from package_paths import case_strategy_directories
        try:
            directories = case_strategy_directories(root, Path(arguments[0]).resolve())
        except (ValueError, OSError) as error:
            print(str(error), file=sys.stderr)
            raise SystemExit(2)
        position = arguments.index('--isabelle-command') if '--isabelle-command' in arguments else len(arguments)
        extra = [value for directory in directories for value in ('--directory', str(directory))]
        arguments[position:position] = extra
    if not any(value in arguments for value in ("-h", "--help", "--isabelle-command")):
        command = shutil.which("isabelle")
        if not command:
            print("Isabelle not found; add it to PATH or use --isabelle-command", file=sys.stderr)
            raise SystemExit(2)
        arguments += ["--isabelle-command", command]
    raise SystemExit(subprocess.run([sys.executable, "-B", str(tool), *arguments]).returncode)
