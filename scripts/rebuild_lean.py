"""Compile the standalone Lean sources in a new directory against pinned packages.

No object of the current project is read. Existing package checkouts and
their library objects are used read-only. See lean/README.md.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parents[1] / "lean"
REV = "5045d0056413266e57c625dcd7c365b10e377c52"
WHITELIST = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:(?:public|private|meta) +)*import +(?:all +)?((?:EffectiveBSD|Family386|A1|A3|Executable|OAI)(?:\.\w+)*)\s*$", re.M)


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def checksum(path):
    return sha256(path.read_bytes()).hexdigest()


def audit(stdout, source):
    targets = re.findall(r"^#print axioms (\S+)", source, re.M)
    seen = set()
    for name, axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                                   stdout, re.M):
        check(name not in seen, f"duplicate audit result {name}")
        seen.add(name)
        check(set(axioms.replace(",", " ").split()) <= WHITELIST, f"axioms for {name}: {axioms}")
    check(len(targets) == len(seen) and set(targets) == seen and seen, "incomplete or empty audit")
    print("Verified axiom responses for", len(targets), "targets.")
    return seen


def package_dirs(folder):
    entries = json.loads((SOURCE / "lake-manifest.json").read_text(encoding="utf8"))["packages"]
    for entry in sorted(entries, key=lambda e: e["name"].lower()):
        name, pin = entry["name"], entry["rev"]
        src = folder / name
        actual = subprocess.check_output(["git", "-C", src, "rev-parse", "HEAD"], text=True).strip()
        check(actual == pin, f"{name} expected {pin}, found {actual}")
        print(name, pin)
        lib = src / ".lake/build/lib/lean"
        if lib.is_dir():
            yield lib.resolve()


def sources():
    found, pending, result = set(), set(), []

    def visit(mod):
        check(mod not in pending, f"import cycle {mod}")
        if mod in found:
            return
        pending.add(mod)
        rel = Path(*mod.split(".")).with_suffix(".lean")
        for dependency in IMPORT.findall((SOURCE/rel).read_text(encoding="utf-8-sig")):
            visit(dependency)
        found.add(mod)
        pending.remove(mod)
        result.append(rel)

    visit("EffectiveBSD")
    for namespace in ("EffectiveBSD", "A1", "A3", "Executable", "Family386", "OAI"):
        missing = set((SOURCE / namespace).rglob("*.lean")) - {SOURCE / r for r in result}
        check(not missing, f"unreachable modules in {namespace}: {missing}")
    return result + [Path("Audit.lean")]


def rebuild(work, libraries, imports):
    modules = sources()
    for rel in modules + [Path("Replay.lean"), Path("lean-toolchain")]:
        (work / rel).parent.mkdir(parents=True, exist_ok=True)
        (work / rel).write_bytes((SOURCE / rel).read_bytes().replace(b"\r\n", b"\n"))
    out = work / ".lake/build/lib/lean"
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(str(x) for x in [out, *libraries]))

    def run(*args, match=None):
        proc = subprocess.run(args, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        text = proc.stdout.decode("utf8", "replace").replace("\r\n", "\n").strip()
        if text:
            print(text, flush=True)
        check(proc.returncode == 0 and "PANIC" not in text and "uncaught exception" not in text,
              f"failed command {args[0]}")
        check(match is None or match in text, f"missing success marker {match}")
        return text

    run("lean", "--version", match=REV)
    for rel in modules:
        print("Compiling", rel.as_posix(), "source SHA256", checksum(work / rel), flush=True)
        base = Path(".lake/build/lib/lean") / rel
        (work / base).parent.mkdir(parents=True, exist_ok=True)
        s = run("lean", "-j1", "-s65536", "-DautoImplicit=false", "-o", base.with_suffix(".olean"),
                "-i", base.with_suffix(".ilean"), rel)
        if "warning:" in s:
            # Keep the pinned source and its style diagnostics verbatim.
            allowed = {
                "Statement/Spec.lean": [52], "Statement/Galois.lean": [54, 55, 56, 63, 64],
                "Statement/H1.lean": [40], "Statement/Points.lean": [32, 33],
                "Pow/Affine.lean": [96, 97, 112], "Pow/Etale.lean": [103],
            }
            path = rel.as_posix().removeprefix("OAI/NumberTheory/ShaAV/")
            lines = [int(x) for x in re.findall(r":(\d+):2: warning: Try this:", s)]
            style = (lines == allowed.get(path)
                     and s.count("warning:") == s.count("linter.style.haveILetI false") == len(lines))
            legacy = (path == "Pow/InfKernel.lean" and s.count("warning:") == 1
                      and ":315:44: warning: `if_pos` has been deprecated:" in s)
            check(rel.parts[:3] == ("OAI", "NumberTheory", "ShaAV") and (style or legacy),
                  f"unreviewed compiler warning in {rel}")
    names = audit(s, (work / "Audit.lean").read_text(encoding="utf-8-sig"))
    run("lean", "-j1", "-s65536", "--run", "Replay.lean", "export",
        match="Export complete, with no imports.")
    closure = work / ".lake/build/proofs/EffectiveBSDProof.olean"
    print("Proof SHA256", checksum(closure), flush=True)
    proof = run("lean", "-j1", "-s65536", "--run", "Replay.lean", "check",
                match="Kernel replay succeeded.")
    check(names == set(re.findall(r"^Replayed (\S+)", proof, re.M)), "replay target mismatch")
    if imports:
        run("leanchecker", "--fresh", "-v", "EffectiveBSD", match="replaying EffectiveBSD with --fresh")
    print("Rebuilt", len(modules), "modules in an empty project directory and replayed all selected proofs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=SOURCE / ".lake/packages")
    parser.add_argument("--out", type=Path, help="new directory to keep after verification")
    parser.add_argument("--imports", action="store_true", help="also run leanchecker --fresh on the root")
    args = parser.parse_args()
    libraries = list(package_dirs(args.packages.resolve()))
    if args.out:
        work = args.out.resolve()
        work.mkdir(parents=True, exist_ok=False)
        rebuild(work, libraries, args.imports)
    else:
        with tempfile.TemporaryDirectory(prefix="effectivebsd-") as work:
            rebuild(Path(work), libraries, args.imports)


if __name__ == "__main__":
    main()
