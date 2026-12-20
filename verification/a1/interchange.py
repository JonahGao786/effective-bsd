#!/usr/bin/env python3
"""Reproduce the additional A1 checks on the original Windows objects.

Use a fresh output directory and trusted inputs. Supply A1Extra.olean from
the diagnostic replay as described in REPLAY.md. The original objects and
the extra recursors are read from separate directories.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from verify_parts import HERE, LEAN_REV, digest, require, verify_files

sys.path.insert(0, str(HERE.parents[1] / "scripts"))
import check_external as ec


def build(work, dist):
    """Compile the unmodified 4.37.0 interchange modules with Lean 4.34.1."""
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="2")
    env["LEAN_SYSROOT"] = subprocess.check_output(
        ["lean", "--print-prefix"], text=True, cwd=work, env=env).strip()
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=work, env=env)
    require(LEAN_REV == ec.LEAN and LEAN_REV in version, "wrong Lean compiler")
    print(version.strip(), flush=True)
    lean = ["lean", "-j1", "-s65536", "-M1500"]
    (work / "LeanExport").mkdir()
    for stem, sha in ec.SOURCES.items():
        source = work / "LeanExport" / (stem + ".lean")
        data = (dist / "src/lean/LeanExport" / source.name).read_bytes()
        source.write_bytes(data if sha256(data).hexdigest() == sha else data.replace(b"\r\n", b"\n"))
        require(digest(source) == sha, "wrong LeanExport source " + stem)
        subprocess.run([*lean, "-R", work, "-o", source.with_suffix(".olean"),
                        "-c", work / (stem + ".c"), source], cwd=work, env=env, check=True)
    shutil.copyfile(HERE / "ExchangeA1.lean", work / "ExchangeA1.lean")
    subprocess.run([*lean, "-o", "ExchangeA1.olean", "-c", "ExchangeA1.c", "ExchangeA1.lean"],
                   cwd=work, env=env, check=True)
    writer = work / "ExchangeA1.exe"
    subprocess.run(["leanc", "-O3", "-o", writer.name, "Basic.c", "Parse.c", "ExchangeA1.c",
                    "-Wl,--stack,134217728"], cwd=work, env=env, check=True)
    print("Exchange program SHA-256", digest(writer), flush=True)
    return writer


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("package", type=Path, help="extracted A1Proof directory")
    p.add_argument("--extra", type=Path, required=True, help="path to A1Extra.olean")
    p.add_argument("--dist", type=Path, required=True, help="Windows Lean 4.37.0 distribution")
    p.add_argument("--out", type=Path, required=True, help="new directory for this check")
    p.add_argument("--jobs", type=int, default=12)
    p.add_argument("--build-only", action="store_true", help="stop after building the exchange tool")
    args = p.parse_args()
    require(args.jobs > 0, "choose a positive number of workers")
    folder, extra, work, dist = (path.resolve() for path in
                                 (args.package, args.extra, args.out, args.dist))
    manifest = json.loads((HERE / "records/proof-manifest.json").read_bytes())
    replay = json.loads((HERE / "records/replay.json").read_bytes())
    verify_files(folder, manifest)
    expected = replay["tracedReplay"]["extraModule"]
    require(digest(extra) == expected, "recursor module differs from the recorded replay")
    work.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(folder / "lean-toolchain", work / "lean-toolchain")
    writer = build(work, dist)
    if args.build_only:
        print("Build only. No proof checker was run.")
        return
    os.chdir(work)
    shutil.copyfile(extra, "A1Extra.olean")
    require(digest(Path("A1Extra.olean")) == expected, "recursor copy")
    os.environ.update(LEAN_NUM_THREADS="2", LEAN_PATH=os.pathsep.join(map(str, (work, folder))))
    os.environ["LEAN_SYSROOT"] = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    jobs = f"--jobs={args.jobs}"
    con = dist / "bin/con-leche.exe"
    nano = dist / "bin/nanoda_bin.exe"
    for tool, sha in [(con, "ab8bd2a6cdf62831fd210cd54a61051e04bc983ddafebee764c92636d40600b2"),
                      (nano, "ac14def6f26ff4d8a3e3ddae79f638bb8e92037658b73d68c1a6239db6c0c6e8")]:
        require(digest(tool) == sha, "wrong checker " + tool.name)
    # Use relative paths because ':' separates the search directories.
    search = ("--search-path=.", "--search-path=" + Path(os.path.relpath(folder, work)).as_posix())
    ec.run(con, "--verified", "--jobs=3", *search, "--check-graph", "A1Extra",
           match="acyclic: 16 modules, 15 import edges")
    data = work / "A1Extra.ndjson"
    ec.NDJSON = data
    ec.run(writer, "write", "A1Extra", output=data)
    original = digest(data)
    print("Export SHA-256", original, flush=True)
    count, total, theorems = ec.inspect()
    require((count, total, theorems) == (438803, 460736, 347388), "declaration counts")
    ec.run(writer, "check", "A1Extra", data,
           match=f"Round trip matched {total} declarations including {theorems} theorems.")
    config = dict(export_file_path=str(data), num_threads=args.jobs, stack_size_bytes=67108864,
                  permitted_axioms=ec.AXIOMS, unpermitted_axiom_hard_error=True,
                  nat_extension=True, string_extension=True, pp_declars=[],
                  pp_to_stdout=True, print_success_message=True)
    settings = work / "nanoda.json"
    settings.write_text(json.dumps(config, indent=2) + "\n", encoding="utf8")
    result = f"accepted {count} declarations (--verified)"
    ec.run(con, "--verified", jobs, "--progress=2%", data, match=result)
    ec.run(nano, settings, match=f"Checked {total} declarations with no errors")
    require(digest(data) == original, "export changed")
    require(digest(Path("A1Extra.olean")) == expected, "recursor module changed")
    verify_files(folder, manifest, False)
    print("Round trip and both external checks passed.")


if __name__ == "__main__":
    main()
