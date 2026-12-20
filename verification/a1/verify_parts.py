#!/usr/bin/env python3
"""Check A1 proof-package digests and invoke the pinned checker on all 15 modules.

The manifest must come from a trusted checkout. Extract the archive in a new
directory. Do not load untrusted native Lean artifacts.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
import sys

HERE = Path(__file__).resolve().parent
LEAN_REV = "5045d0056413266e57c625dcd7c365b10e377c52"
EXPECTED = {"A1Proof.olean", *(f"A1Part{n:04}.olean" for n in range(14))}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def verify_files(folder, manifest, check_all=True):
    objects = manifest["objects"]
    require({n for n in objects if n.endswith(".olean")} == EXPECTED, "invalid module list")
    require({x.name for x in folder.glob("*.olean*")} == EXPECTED, "unexpected local module")
    with (HERE / "records/ranges.tsv").open(encoding="utf8") as f:
        shards = {r["part"] + ".olean": r["sha256"] for r in csv.DictReader(f, delimiter="\t")}
    require(len(shards) == 14 and all(objects[k] == v for k, v in shards.items()), "shard ledger")
    for name, want in objects.items():
        item = folder / name
        require(folder in item.resolve().parents and not item.is_symlink(), str(item))
        if check_all or name in EXPECTED:
            require(digest(item) == want, "digest mismatch for " + name)
    print("Verified the index and all 14 proof parts.", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("package", type=Path, help="extracted A1Proof directory")
    p.add_argument("--out", type=Path, required=True, help="new directory for logs")
    p.add_argument("--lean4lean", type=Path, help="binary built with Lean 4.34.1")
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--inventory-only", action="store_true", help="stop after inventory and statement checks")
    modes.add_argument("--prepare-only", action="store_true", help="also prepare the native copy")
    modes.add_argument("--lean4lean-only", action="store_true", help="skip the native checker")
    args = p.parse_args()
    if args.lean4lean_only and not args.lean4lean:
        p.error("--lean4lean-only requires --lean4lean")
    folder = args.package.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    manifest = json.loads((HERE / "records/proof-manifest.json").read_bytes())
    verify_files(folder, manifest)
    (out / "lean-toolchain").write_bytes((folder / "lean-toolchain").read_bytes())
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="2")
    version = subprocess.check_output(["lean", "--version"], env=env, cwd=out, text=True)
    print(version.strip())
    require("version 4.34.1," in version and LEAN_REV in version, "wrong Lean compiler")

    def run(name, args, success, search=folder):
        path = out / (name + ".txt")
        print("Running", *args, flush=True)
        start = time.monotonic()
        runenv = dict(env, LEAN_PATH=str(search))
        with path.open("xb") as f:
            proc = subprocess.run(args, cwd=out, env=runenv, stdout=f, stderr=subprocess.STDOUT)
        txt = path.read_text(encoding="utf8", errors="replace")
        require(proc.returncode == 0 and success in txt, "check failed, see " + str(path))
        require(not any(k in txt for k in ("PANIC", "uncaught exception", "error:", "sorryAx")),
                "inspect " + str(path))
        print(txt[-640:], flush=True)
        print(name, "exit 0, seconds", round(time.monotonic() - start, 2), flush=True)

    run("inventory", ["lean", "-j2", "-s65536", "--run", str(HERE / "InventoryA1.lean")],
        "Expected lean4lean addDecl calls 438803")
    run("statement", ["lean", "-j1", "-R", str(HERE), "-o", "Target.olean",
                      str(HERE / "Target.lean")], "")
    run("check-statement", ["lean", "-j1", "-s65536", "--run", str(HERE / "CheckTarget.lean"),
                            "Target.olean"], "Kernel check succeeded for A1BodyCheck")
    if args.inventory_only:
        print("Inventory and statement checks only. No full replay was requested.")
        return
    if not args.lean4lean_only:
        # Preserve all original objects. PrepareReplay compares the modified
        # part to the original after restoring the two reducibility hints.
        native = out / "native"
        native.mkdir()
        part = "A1Part0009.olean"
        for name in sorted(EXPECTED - {part}):
            file = native / name
            try:
                file.hardlink_to(folder / name)
            except OSError:
                shutil.copyfile(folder / name, file)
            require(digest(file) == manifest["objects"][name], "bad copied file " + name)
        run("prepare", ["lean", "-j2", "-s65536", "--run", str(HERE / "PrepareReplay.lean"),
                        str(folder / part), str(native / part)],
            "Compared 32688 declarations. Only the two listed hints differ.")
        expected = {name: manifest["objects"][name] for name in EXPECTED}
        expected[part] = digest(native / part)
        replay = json.loads((HERE / "records/replay.json").read_bytes())
        require(expected[part] == replay["nativePart0009"], "native part differs from the record")
        print("Part 0009 after hint adjustment", expected[part], flush=True)
        if args.prepare_only:
            print("Preparation only. No kernel replay was requested.")
            return
        run("leanchecker", ["leanchecker", "--fresh", "-v", "A1Proof"],
            "replaying A1Proof with --fresh", native)
        require({file.name for file in native.glob("*.olean*")} == EXPECTED, "native files changed")
        for name, want in expected.items():
            require(digest(native / name) == want, "native file changed " + name)
    if args.lean4lean:
        print("Lean4Lean SHA-256", digest(args.lean4lean.resolve()), flush=True)
        run("lean4lean", [str(args.lean4lean.resolve()), "--fresh", "A1Proof"],
            "checked 438803 declarations")
    verify_files(folder, manifest, False)


if __name__ == "__main__":
    main()
