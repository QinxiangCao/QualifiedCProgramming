#!/usr/bin/env python3
"""Run a build and record its failing Rocq files as a tiny FIFO."""

import re
import subprocess
import sys
from pathlib import Path


if "--" not in sys.argv or not 2 <= sys.argv.index("--") < len(sys.argv) - 1:
    raise SystemExit("usage: rocq_failure_queue.py QUEUE -- COMMAND ...")

split = sys.argv.index("--")
queue, command = Path(sys.argv[1]), sys.argv[split + 1 :]
pattern = re.compile(r'^File "(?:\./)?([^\"]+\.v)", line (\d+),')
seen = set()
queue.parent.mkdir(parents=True, exist_ok=True)

process = subprocess.Popen(
    command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
)
assert process.stdout is not None
with queue.open("w") as output:
    for line in process.stdout:
        print(line, end="", flush=True)
        match = pattern.match(line)
        if match and match.group(1) not in seen:
            seen.add(match.group(1))
            output.write(f"{match.group(1)}:{match.group(2)}\n")
            output.flush()

status = process.wait()
raise SystemExit(status)
