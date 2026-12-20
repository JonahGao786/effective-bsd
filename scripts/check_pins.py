"""Verify the complete set of bundled Family 386 modules, normalized to LF.

Use --checkout to compare every file with Git objects at the published pin
and --source to compare with a directory of extracted Lean sources.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "verification/upstream/bundled.tsv"
REVISION = "25d68c071b4859f800ddbe07a3d51f37830104d2"


def verify(checkout=None, source=None):
    entries = MANIFEST.read_text(encoding="utf8").splitlines()
    rows = [row.split("\t") for row in entries[1:]]
    paths = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "lean/OAI").rglob("*.lean"))
    if not paths or [row[0] for row in rows] != paths:
        raise ValueError("missing, extra, duplicate or unsorted Lean modules")
    total = 0
    for rel, oid, digest in rows:
        data = (ROOT / rel).read_bytes().replace(b"\r\n", b"\n")
        obj = b"blob %d\0" % len(data) + data
        if hashlib.sha1(obj).hexdigest() != oid or hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"pinned bytes differ in {rel}")
        if checkout is not None and data != subprocess.check_output(
                ["git", "-C", str(checkout), "cat-file", "blob", REVISION + ":" + rel]):
            raise ValueError(f"pinned Git source differs in {rel}")
        if source is not None and data != (source / rel).read_bytes().replace(b"\r\n", b"\n"):
            raise ValueError(f"source bytes differ in {rel}")
        total += len(data)
    print(f"{len(rows)} Family 386 sources checked, {total} bytes at {REVISION}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="Git repository of openai/math")
    parser.add_argument("--source", type=Path, help="directory containing lean/OAI")
    args = parser.parse_args()
    verify(args.checkout, args.source)
