#!/usr/bin/env python3
"""Check A1 against an ordinary pinned upstream build, or audit a proof archive.

Run from the repository root with Python 3.11 or later. The ordinary path needs
a full checkout of openai/math. The archive path needs only the pinned Lean
toolchain, this directory, a trusted digest and the uncompressed proof file.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

import check_audit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCAL = ROOT / "lean"
UPSTREAM = HERE.parent / "upstream"
PIN = "25d68c071b4859f800ddbe07a3d51f37830104d2"
VERSION = "4.34.1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
ENTRY = "ResidueA1"
BAD = ("PANIC", "uncaught exception", "declaration uses 'sorry'", "declaration uses " + chr(96) + "sorry" + chr(96))


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def output(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True, encoding="utf8").strip()


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run(cmd, cwd, log, env=None):
    print("Running", *cmd, flush=True)
    with log.open("xb") as f:
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
    txt = log.read_text(encoding="utf8", errors="replace")
    if proc.returncode or any(w in txt for w in BAD):
        raise RuntimeError(f"Check failed in {log.name}\n{txt[-3000:]}")
    return txt


def lean_version(cwd):
    version = output(["lean", "--version"], cwd)
    require(f"version {VERSION}," in version or f"version {VERSION} (" in version, version)
    return version


def confirm_checkout(up):
    require(output(["git", "rev-parse", "HEAD"], up) == PIN, "wrong upstream revision")
    changes = output(["git", "status", "--porcelain", "--untracked-files=all", "--",
                      "lean/OAI", "lean/lakefile.lean", "lean/lake-manifest.json",
                      "lean/lean-toolchain"], up)
    require(not changes, "modified upstream source tree\n" + changes[:400])
    require((up / "lean/lean-toolchain").read_text().strip() ==
            (LOCAL / "lean-toolchain").read_text().strip(), "toolchain mismatch")
    for p in (up / "lean", LOCAL):
        require(MATHLIB in (p / "lake-manifest.json").read_text(), "wrong mathlib pin")
    for m in ("BSD", "EllipticRank"):
        src = Path("OAI/NumberTheory") / m / "Statement.lean"
        require((LOCAL / src).read_bytes() == (up / "lean" / src).read_bytes(), str(src))


def ordinary(up, out, build):
    confirm_checkout(up)
    upstream = up / "lean"
    print(lean_version(LOCAL))
    if build:
        for cwd, name in ((LOCAL, "Family386.Residue"), (upstream, "OAI.NumberTheory.BSD")):
            subprocess.run(["lake", "build", name], cwd=cwd, check=True)
    confirm_checkout(up)
    # Ask Lake to supply the upstream dependency paths, retaining spaces in paths.
    script = "import os; print(os.environ.get('LEAN_PATH', ''))"
    raw = output(["lake", "env", sys.executable, "-c", script], upstream)
    extra = [str((upstream / x).resolve()) for x in raw.split(os.pathsep) if x]
    a = upstream / ".lake/build/lib/lean"
    b = LOCAL / ".lake/build/lib/lean"
    require((a / "OAI/NumberTheory/BSD.olean").is_file(), "missing actual upstream BSD module")
    require((b / "Family386/Residue.olean").is_file(), "missing local application module")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(dict.fromkeys(
        [str(a), *extra, str(b), str(out)])))
    for name in (ENTRY, "AuditA1"):
        src = UPSTREAM / (name + ".lean")
        shutil.copyfile(src, out / src.name)
        log = out / (name + ".log")
        text = run(["lean", "-j2", "-s65536", "-DautoImplicit=false",
                    "-o", name + ".olean", src.name], out, log, env)
        require(src.read_bytes() == (out / src.name).read_bytes(), "entry point changed")
        if name == "AuditA1":
            print(text)
            print(check_audit.check(text))
    return env


def extract(out, env, size):
    """Select all declarations reachable from the *compiled* entry point."""
    def reader(label, *args):
        cmd = ["lean", "-j2", "-s131072", "--run", str(HERE / "A1Slices.lean"), *args]
        return run(cmd, out, out / (label + ".log"), env)
    reader("graph", "graph", "graph.tsv", ENTRY)
    graph = (out / "graph.tsv").read_text(encoding="utf8").splitlines()
    seen = set()
    groups, group, used = [], [], 0
    for line in graph:
        mod, _, _, deps = line.split("\t")
        require(mod not in seen and all(n in seen for n in deps.split(",") if n), mod)
        seen.add(mod)
    require({"OAI.NumberTheory.BSD", "Family386.Residue", ENTRY} <= seen, "missing inputs")
    for line in reversed(graph):
        mod, layout, file, _ = line.split("\t")
        p = Path(file)
        if not p.is_absolute():
            p = out / p
        tails = ("", ".server", ".private") if layout == "split" else ("",)
        n = sum(Path(str(p) + s).stat().st_size for s in tails)
        if group and used + n > size * 1024**2:
            groups.append(group)
            group, used = [], 0
        group.append(line)
        used += n
    if group:
        groups.append(group)
    inventory = []
    previous = "-"
    for i, group in enumerate(groups):
        name = f"Part{i:04}"
        listing = name + ".tsv"
        (out / listing).write_text("\n".join(group) + "\n", encoding="utf8", newline="\n")
        part = name + ".olean"
        reader(name, "range", listing, previous, part, *([check_audit.RESULT] if i == 0 else []))
        previous = name + ".pending"
        inventory.append(part)
    (out / "parts.txt").write_text("\n".join(inventory) + "\n", encoding="utf8", newline="\n")
    archive = out / "A1Proof.olean"
    reader("finish", "finish", "final", "parts.txt", previous, archive.name)
    reader("compare", "subset", "parts.txt", archive.name)
    return archive


def replay(archive, out):
    print(lean_version(LOCAL))
    env = dict(os.environ, LEAN_PATH=str(archive.parent))
    log = out / "replay.log"
    txt = run(["lean", "-j2", "-s131072", "--run", str(HERE / "A1Slices.lean"),
               "test", "final", str(archive)], out, log, env)
    require("Replayed all types and bodies." in txt, "incomplete replay")
    print(txt[-700:])
    run(["leanchecker", "--fresh", "-v", "A1Proof"], out, out / "leanchecker.log", env)
    print("leanchecker exited successfully.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--upstream", type=Path, help="root of the pinned openai/math checkout")
    src.add_argument("--proof", type=Path, help="uncompressed A1Proof.olean")
    p.add_argument("--sha256", help="expected digest of the uncompressed archive")
    p.add_argument("--use-built", action="store_true", help="reuse the two ordinary Lake builds")
    p.add_argument("--extract", action="store_true", help="also export and replay the ordinary build")
    p.add_argument("--chunk-mib", default=860, type=int)
    p.add_argument("--out", type=Path, required=True, help="new output directory")
    a = p.parse_args()
    require(a.chunk_mib > 0, "chunk size must be positive")
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(LOCAL / "lean-toolchain", out / "lean-toolchain")
    if a.proof:
        path = a.proof.resolve()
        require(path.name == "A1Proof.olean", "use the original module name")
        require(a.sha256 and digest(path) == a.sha256.lower(), "supply the trusted archive digest")
        replay(path, out)
    else:
        env = ordinary(a.upstream.resolve(), out, not a.use_built)
        if a.extract:
            path = extract(out, env, a.chunk_mib)
            print("SHA-256", digest(path))
            replay(path, out)


if __name__ == "__main__":
    main()
