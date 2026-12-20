#!/usr/bin/env python3
"""Check the recorded local sources and optionally all 14,602 pinned upstream inputs."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
BASE = HERE / "records"
PIN = "25d68c071b4859f800ddbe07a3d51f37830104d2"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def rows(name):
    with (BASE / name).open(encoding="utf8", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")


def filename(name):
    check(all(re.fullmatch(r"\w+", x) for x in name.split(".")), name)
    return Path(*name.split(".")).with_suffix(".lean")


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args]).decode("utf8").strip()


def verify(up=None):
    data = json.loads((BASE / "inventory.json").read_bytes())
    check(data["source"]["commit"] == PIN, "source revision")
    summary = data["checked"]
    check(summary["outstanding"] == 0 and summary["covered"] == 14602, "coverage")
    root = summary["roots"]["OAI.NumberTheory.BSD"]
    check(root["covered"] == root["closure"] == 14602, "BSD root")
    local = {}
    for row in rows("local.tsv"):
        mod = row["module"]
        raw = (HERE.parents[1] / "lean" / filename(mod)).read_bytes()
        check(mod not in local and hashlib.sha256(raw).hexdigest() == row["source_sha256"], mod)
        local[mod] = row["source_sha256"]
    check(len(local) == 33 and "Family386.Residue" in local, "local source list")
    print("Checked", len(local), "local source files including the two shared statements.")
    if up:
        check(git(up, "rev-parse", "HEAD") == PIN, "upstream HEAD")
        check(git(up, "rev-parse", "HEAD^{tree}") == data["source"]["tree"], "upstream tree")
        tree = {}
        listing = git(up, "ls-tree", "-rz", "--full-tree", PIN, "--", "lean/OAI")
        for ent in listing.rstrip("\0").split("\0"):
            meta, path = ent.split("\t", 1)
            tree[path] = meta.split()[-1]
    modules = {}
    for n, row in enumerate(rows("modules.tsv"), 1):
        mod = row["module"]
        check(n == int(row["index"]) and mod not in modules, mod)
        modules[mod] = row
        if mod in local:
            check(row["sha256"] == local[mod], "statement mismatch " + mod)
        if up:
            p = Path("lean") / filename(mod)
            check(tree[p.as_posix()] == row["git_blob"], str(p))
            raw = (up / p).read_bytes()
            check(hashlib.sha256(raw).hexdigest() == row["sha256"], str(p))
            blob = b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw
            check(hashlib.sha1(blob).hexdigest() == row["git_blob"], str(p))
    check(len(modules) == 14602, "upstream count")
    check(set(local) & set(modules) == {"OAI.NumberTheory.BSD.Statement",
                                       "OAI.NumberTheory.EllipticRank.Statement"}, "shared inputs")
    check(modules["OAI.NumberTheory.BSD"]["owner"] == root["owner"], "proof provider")
    print("Verified the upstream source files." if up else
          "Checked ledger consistency only. Use --upstream to verify the pinned source files.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="Git checkout of openai/math with LF line endings")
    verify(parser.parse_args().upstream)
