#!/usr/bin/env python3
"""Build both libraries, audit the manuscript endpoints, then replay the proofs."""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LOGS = Path(".lake/verification")


def run(log, command, required=()):
    print(f"$ {' '.join(command)}  →  {LOGS / log}", flush=True)
    with (LOGS / log).open("w", encoding="utf-8") as handle:
        proc = subprocess.run(command, stdout=handle, stderr=subprocess.STDOUT)
    text = (LOGS / log).read_text(encoding="utf-8")
    if (proc.returncode or re.search(r"(?i)\b(?:panic\b|error:)|uses .sorry.|sorryAx", text)
            or not all(item in text for item in required)):
        print("\n".join(text.splitlines()[-30:]), file=sys.stderr)
        raise SystemExit(f"Check failed. See {LOGS / log}")
    return text


def main():
    os.chdir(ROOT)
    LOGS.mkdir(parents=True, exist_ok=True)
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    run("Build.log", ["lake", "build", "PolynomialWigner_Paper", "PolynomialWigner"],
        ["Build completed successfully."])
    lean = ["lake", "env", "lean"]
    types = Path("audit/Types.lean").read_text(encoding="utf-8")
    expected = re.findall(r"^#check (\S+)", types, re.MULTILINE)
    run("Types.txt", lean + ["audit/Types.lean"], expected)
    audit = run("Verify.log", lean + ["audit/Verify.lean"])
    checked = re.findall(r"AUDIT\|([^|]+)\|", audit)
    if checked != expected or len(set(checked)) != 85:
        raise SystemExit("The proof audit does not match the 85 declarations in audit/Types.lean.")
    print(f"PASS axiom and dependency checks for {len(checked)} declarations.", flush=True)
    replay = run("Replay.log", [sys.executable, "audit/replay.py", "--all"],
                 ["PASS replayed ", "PASS found all "])
    print(replay.rstrip())


if __name__ == "__main__":
    main()
