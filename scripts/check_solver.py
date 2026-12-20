"""Run the Lean reference search and compare with two other implementations.

Use python -B -m scripts.check_solver after building the library.
The CLI imports the same objects as the audited theorem.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import os
from pathlib import Path
import subprocess

from algorithms.congruent import is_congruent
from algorithms.lattice import central_value
from scripts.rebuild_lean import SOURCE, REV, check, checksum, package_dirs


def exercise(objects, packages):
    libraries = list(package_dirs(packages.resolve()))
    args = ("lean", "-j1", "-s65536", "-DautoImplicit=false", "--run", "DecideCLI.lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, [objects.resolve(), *libraries])))
    version = subprocess.check_output(["lean", "--version"], cwd=SOURCE, env=env, text=True)
    check(REV in version, "wrong Lean compiler")
    print(version.strip())
    print("DecideCLI.lean SHA256", checksum(SOURCE / "DecideCLI.lean"))

    def run(*params):
        cmd = (*args, *map(str, params))
        print("$", " ".join(cmd), flush=True)
        proc = subprocess.run(cmd, cwd=SOURCE, env=env, encoding="utf8",
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        answer = proc.stdout.strip()
        print(answer, flush=True)
        check(proc.returncode == 0 and "PANIC" not in answer, "Lean interpreter failure")
        return answer

    inputs = (0, 5, 6, 7, 13, 20, 34, 41, 1, 2, 3, 4, 8, 12, 14, 21, 28, 96)
    expected = [f"{n} {str(bool(n) and is_congruent(n)).lower()}" for n in inputs]
    check(run("solve", *inputs).splitlines() == expected, "solver mismatch")
    print("Matched the zero convention and the signed counts on 17 positive inputs.")
    check(run("stage", 5, 0) == "some true", "unexpected first stage")
    real, imag, radius, result = run("disk", 1, 3, 16).split()
    x, y, r = map(Fraction, (real, imag, radius))
    check(r >= 0 and result == "true" and max(abs(x), abs(y)) > r, "nonvanishing test failed")
    lo, hi, bits = central_value(1, 32)
    ends = (Fraction(lo, 2**bits), Fraction(hi, 2**bits))
    check(all((x-t)**2 + y*y <= r*r for t in ends), "interval outside the Lean disk")
    print("Both endpoints of the 32-bit Python interval belong to the Lean disk.")
    print("Lean interpreter checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--objects", type=Path, default=SOURCE / ".lake/build/lib/lean")
    parser.add_argument("--packages", type=Path, default=SOURCE / ".lake/packages")
    options = parser.parse_args()
    exercise(options.objects, options.packages)
