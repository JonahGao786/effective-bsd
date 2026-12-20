"""Replay the exported proof with lean4lean, Nanoda and con-leche.

Adapted from the Erdős 137 verification tools. See NOTICE.
Run the build, Audit.lean and both Replay.lean steps first.
Supply a 4.37.0 distribution for the two standalone checkers and
interchange sources. Use only Lean 4.34.1 to compile Lean code.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
ROOT = Path(__file__).resolve().parents[1] / "lean"
P = Path(".lake/build/proofs")
W = Path(".lake/build/exchange")
SUFFIX = ".exe" if os.name == "nt" else ""
ORIGINAL = P / "EffectiveBSDProof.olean"
COMPLETE = P / "EffectiveBSDComplete.olean"
NDJSON = P / "proof.ndjson"
CONFIG = P / "nanoda.json"
SOURCES = {
    "Basic": "2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa",
    "Parse": "93eb2df13abd809e8ec040acc544d0030a01024cd47e7d2c27455f8debb97972"
}
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def digest(path):
    result = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024*1024), b""):
            result.update(block)
    return result.hexdigest()


def run(*cmd, output=None, match=None):
    if output is None:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = p.stdout
    else:
        with output.open("wb") as stream:
            p = subprocess.run(cmd, stdout=stream, stderr=subprocess.PIPE)
        log = p.stderr
    text = log.decode("utf8", "replace").rstrip()
    if text:
        print(text, flush=True)
    require(p.returncode == 0 and "PANIC" not in text and "uncaught exception" not in text,
            f"{Path(cmd[0]).name} failed with code {p.returncode}")
    if match is not None:
        require(match in text, f"Missing result {match}")
    return text


def inspect():
    fields = ("def", "thm", "axiom", "quot", "opaque", "inductive")
    count, extra = Counter(), 0
    with NDJSON.open("rb") as stream:
        meta = json.loads(next(stream))["meta"]
        require(meta["lean"]["githash"] == LEAN and meta["format"]["version"] == "3.1.0",
                "unexpected compiler or interchange version")
        for line in stream:
            key = line.partition(b":")[0]
            count[key] += 1
            if key == b'{"inductive"':
                info = json.loads(line)["inductive"]
                extra += sum(len(info[j]) for j in ("types", "ctors", "recs")) - 1
    records = {k: count[b'{"' + k.encode() + b'"'] for k in fields}
    total = sum(records.values())
    require(records["axiom"] == 3 and records["thm"] > 0 and records["quot"] == 4,
            "unexpected declaration counts")
    print("NDJSON declaration records", records, "grouped", total, "expanded", total + extra)
    return total, total + extra, records["thm"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dist", type=Path, required=True, help="Lean 4.37.0 distribution")
    parser.add_argument("--lean4lean", type=Path, required=True, help="4.34.1 build of lean4lean")
    args = parser.parse_args()
    dist, l4l = args.dist.resolve(), args.lean4lean.resolve()
    os.chdir(ROOT)
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.environ["LEAN_PATH"] = os.pathsep.join(str(x.resolve()) for x in (P, W))
    os.environ["LEAN_SYSROOT"] = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    run("lean", "--version", match=LEAN)
    start = digest(ORIGINAL)
    print("Original SHA256", start)
    run("leanchecker", "--fresh", "-v", ORIGINAL.stem,
        match=f"replaying {ORIGINAL.stem} with --fresh")
    lean = ("lean", "-j1", "-s65536")
    inventory = run(*lean, "--run", "Inventory.lean", ORIGINAL)
    expected = int(re.search(r"Expected lean4lean addDecl calls (\d+)", inventory)[1])
    print("lean4lean SHA256", digest(l4l))
    run(l4l, "--fresh", ORIGINAL.stem, match=f"checked {expected} declarations")
    run(*lean, "--run", "Complete.lean", ORIGINAL, COMPLETE, COMPLETE.stem,
        match="Original types and bodies matched.")
    objhash = digest(COMPLETE)
    print("Completed SHA256", objhash)
    writer = W / ("Exchange" + SUFFIX)
    (W / "LeanExport").mkdir(parents=True, exist_ok=True)
    for name, sha in SOURCES.items():
        source = W / "LeanExport" / (name + ".lean")
        data = (dist / "src/lean/LeanExport" / source.name).read_bytes()
        if sha256(data).hexdigest() != sha:
            data = data.replace(b"\r\n", b"\n")
        require(sha256(data).hexdigest() == sha, f"unexpected source {name}")
        source.write_bytes(data)
        run(*lean, "-R", W, "-o", source.with_suffix(".olean"), "-c", W / (name + ".c"), source)
    run(*lean, "-o", W / "Exchange.olean", "-c", W / "Exchange.c", "Exchange.lean")
    run("leanc", "-O3", "-o", writer, W / "Basic.c", W / "Parse.c", W / "Exchange.c")
    print("Exchange SHA256", digest(writer))
    run(writer, "write", COMPLETE.stem, output=NDJSON)
    exhash = digest(NDJSON)
    print("NDJSON SHA256", exhash)
    records, total, thms = inspect()
    run(writer, "check", COMPLETE, NDJSON,
        match=f"Round trip matched {total} declarations including {thms} theorems.")
    config = dict(export_file_path=str(NDJSON), num_threads=1, stack_size_bytes=67108864,
                  permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
                  nat_extension=True, string_extension=True, pp_declars=[],
                  pp_to_stdout=True, print_success_message=True)
    CONFIG.write_text(json.dumps(config, indent=2) + "\n", encoding="utf8")
    nano = dist / "bin" / ("nanoda_bin" + SUFFIX)
    con = dist / "bin" / ("con-leche" + SUFFIX)
    print("Nanoda SHA256", digest(nano))
    run(nano, CONFIG, match=f"Checked {total} declarations with no errors")
    print("con-leche SHA256", digest(con))
    result = f"accepted {records} declarations (--verified)"
    run(con, "--verified", "--jobs=1", NDJSON, match=result)
    flags = (con, "--verified", "--jobs=1", "--search-path=" + P.as_posix())
    run(*flags, "--check-graph", COMPLETE.stem, match="acyclic: 1 modules, 0 import edges")
    run(*flags, "--olean", COMPLETE.stem, match=result)
    require(digest(ORIGINAL) == start and digest(COMPLETE) == objhash and digest(NDJSON) == exhash,
            "objects changed during checks")
    print("All proof-object and interchange checks passed.")


if __name__ == "__main__":
    main()
