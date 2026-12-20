#!/usr/bin/env python3
"""Check the two compiled A1 packages directly with con-leche on Windows.

Use two freshly extracted directories on the same drive. Take the script
and both manifests from a trusted source checkout. No Lean installation,
Mathlib build, local exchange tool or NDJSON export is required.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

from verify_parts import HERE, digest, require, verify_files


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("package", type=Path, help="extracted A1Proof directory")
    p.add_argument("extra", type=Path, help="extracted A1Extra directory")
    p.add_argument("--con-leche", type=Path, required=True, help="pinned Windows executable")
    p.add_argument("--jobs", type=int, default=2, help="worker count, use 1 to reduce memory")
    args = p.parse_args()
    require(args.jobs > 0, "choose a positive number of workers")
    folder, work, checker = (x.resolve() for x in (args.package, args.extra, args.con_leche))
    manifest = json.loads((HERE / "records/proof-manifest.json").read_bytes())
    recursors = json.loads((HERE / "records/extra-manifest.json").read_bytes())
    evidence = json.loads((HERE / "records/interchange.json").read_bytes())
    verify_files(folder, manifest)
    require(digest(checker) == evidence["runs"]["con-json"]["binary"], "wrong con-leche version")
    require({f.name for f in work.glob("*.olean*")} == {"A1Extra.olean"}, "unexpected module")
    extra = work / "A1Extra.olean"
    require(not extra.is_symlink() and digest(extra) == recursors["module"] == evidence["export"]["added"],
            "wrong recursor file")
    search = Path(os.path.relpath(folder, work)).as_posix()
    require(":" not in search, "extract both packages to the same drive")
    flags = ["--search-path=.", "--search-path=" + search]

    def invoke(options, mode, required):
        cmd = [checker, "--verified", *options, *flags, mode, "A1Extra"]
        lines = []
        with subprocess.Popen(cmd, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf8", errors="replace") as run:
            for line in run.stdout:
                print(line, end="", flush=True)
                lines.append(line)
        text = "".join(lines)
        require(run.returncode == 0 and all(row in text for row in required), "check failed")

    invoke(["--jobs=3"], "--check-graph", ["acyclic: 16 modules, 15 import edges"])
    invoke([f"--jobs={args.jobs}", "--progress=2%"], "--olean",
           ["checking the blocks of 460736 constants", "0 built-in prelude records synthesised",
            "accepted 438803 declarations (--verified)"])
    verify_files(folder, manifest, False)
    require(digest(extra) == recursors["module"], "recursor file changed")
    print("Verified the compiled proof with con-leche.")


if __name__ == "__main__":
    main()
