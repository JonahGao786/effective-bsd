#!/usr/bin/env python3
"""Resolve and check selected Family 386 source closures, without elaboration.

Python 3.10+, Git, Lean 4.34.1. The only Lean program run here reads headers.
The comparator targets are read as plain text and never imported.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
RECORDS = BASE / "verification" / "upstream"
REV = "25d68c071b4859f800ddbe07a3d51f37830104d2"
TREE = "13ae10ea3f57f27ad97d081884434f99fdc44983"
URL = "https://github.com/openai/math.git"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
CHALLENGES = ("BSD", "ShaAV", "ShaFiniteness")
META = ["history.md", "lean/LICENSE", "lean/README.md", "lean/docs/386.md",
        "lean/lean-toolchain", "lean/lake-manifest.json", "lean/lakefile.lean",
        "lean/formalization.yaml", "lean/ComparatorChallenges/README.md"] + [
    f"lean/ComparatorChallenges/{name}.{suffix}"
    for name in CHALLENGES for suffix in ("json", "lean")
]
INTERFACES = ("BSD.Statement", "BSD.C16.EPS", "EllipticRank.Statement",
              "RankCircuits.Arithmetic", "ShaAV.Descent.Interfaces",
              "ShaAV.Selmer.Finite", "ShaAV.Pow.Points", "ShaFiniteness.Statement")
PROOFS = ("BSD", "BSD.RADCOM", "BSD.WeakBSD", "EllipticRank", "EllipticRank.Main",
          "RankCircuits.LT.Coda", "ShaAV", "ShaAV.Finiteness", "ShaAV.Comparator",
          "ShaFiniteness", "ShaFiniteness.Comparator")
# Deliberately count words in comments too. These are not axiom traces.
TERMS = re.compile(rb"\b(?:sorry|sorryAx|admit|axiom|axioms|native_decide|unsafe|"
                   rb"unsafeCast|mkSorry|implemented_by)\b")


def ensure(ok, reason):
    if not ok:
        raise ValueError(reason)


def json_text(data):
    return json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def blob_id(data):
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data, usedforsecurity=False).hexdigest()


class Source:
    """A path-confined copy of selected regular Git blobs from a shallow fetch."""

    def __init__(self, work, fetch):
        self.work = work.resolve()
        self.repo = self.work / "repo"
        self.src = self.work / "source"
        self.fetch = fetch
        if not self.repo.exists():
            ensure(fetch, "No local snapshot. Use --fetch to create one.")
            self.repo.mkdir(parents=True)
            self.git("init", "--quiet", "--bare")
            self.git("remote", "add", "origin", URL)
            self.git("config", "remote.origin.promisor", "true")
            self.git("config", "remote.origin.partialclonefilter", "blob:none")
        ensure((self.repo / ".git").is_dir() or (self.repo / "HEAD").is_file(),
               "Expected a dedicated Git repository")
        if fetch:
            ensure(self.git("remote", "get-url", "origin").decode().strip() == URL,
                   "Unexpected upstream URL")
            if self.git("cat-file", "--batch-check", data=(REV + "\n").encode()).endswith(b" missing\n"):
                self.git("fetch", "--no-tags", "--filter=blob:none", "--depth=1", "origin", REV)
                self.git("update-ref", "refs/heads/pinned", REV)
        ensure(self.git("rev-parse", REV + "^{tree}").decode().strip() == TREE,
               "Unexpected root tree")
        listing = self.git("-c", "core.quotePath=false", "ls-tree", "-rz", REV, "lean", "history.md")
        self.tree = {}
        for line in listing.decode().split("\0"):
            if line:
                meta, path = line.split("\t", 1)
                mode, kind, oid = meta.split()
                if mode in ("100644", "100755") and kind == "blob":
                    self.tree[path] = oid

    def git(self, *args, data=b""):
        cmd = ["git", "-C", str(self.repo), "-c", "fetch.negotiationAlgorithm=noop", *args]
        return subprocess.run(cmd, input=data, stdout=subprocess.PIPE, check=True,
                              env={**os.environ, "GIT_NO_LAZY_FETCH": "1"}).stdout

    def dest(self, path):
        out = self.src / path
        ensure(out.resolve().is_relative_to(self.src.resolve()), f"Invalid source path {path}")
        return out

    def materialize(self, paths):
        todo = []
        for path in paths:
            out = self.dest(path)
            if out.exists():
                ensure(blob_id(out.read_bytes()) == self.tree[path], f"Modified file {path}")
            else:
                todo.append(path)
        for start in range(0, len(todo), 700):
            chunk = todo[start:start + 700]
            data = "".join(self.tree[p] + "\n" for p in chunk).encode("ascii")
            status = self.git("cat-file", "--batch-check", data=data)
            missing = [l.split()[0] for l in status.splitlines() if l.endswith(b" missing")]
            if missing:
                ensure(self.fetch, "Missing local blobs. Run with --fetch.")
                self.git("fetch", "--no-write-fetch-head", "--no-tags", "--no-auto-gc",
                         "--filter=blob:none", "--stdin", "origin", data=b"\n".join(missing) + b"\n")
            buf = self.git("cat-file", "--batch", data=data)
            pos = 0
            for path in chunk:
                ix = buf.index(b"\n", pos)
                oid, kind, n = buf[pos:ix].split()
                value = buf[ix + 1:ix + 1 + int(n)]
                pos = ix + 2 + int(n)
                ensure(kind == b"blob" and oid.decode() == self.tree[path] == blob_id(value),
                       f"Blob verification failed {path}")
                target = self.dest(path)
                target.parent.mkdir(exist_ok=True, parents=True)
                with target.open("xb") as handle:
                    handle.write(value)
            ensure(pos == len(buf), "Unexpected Git batch output")
            print(f"Materialized {start + len(chunk)} of {len(todo)} missing sources", flush=True)


def expand_index(source, index):
    """Each index line names one module or all descendants of a namespace."""
    lines = (RECORDS / index).read_text(encoding="utf8").splitlines()
    exact = {s for s in lines if not s.endswith(".*")}
    prefix = tuple(s[:-1] for s in lines if s.endswith(".*"))
    modules = {}
    for path in source.tree:
        if path.startswith("lean/OAI/") and path.endswith(".lean"):
            mod = path[5:-5].replace("/", ".")
            if mod in exact or mod.startswith(prefix):
                ensure(mod not in modules, f"Ambiguous module {mod}")
                modules[mod] = path
    ensure(not exact.difference(modules), "Unexpected module names in the index")
    return dict(sorted(modules.items()))


def headers(source, modules, lean, label):
    check = subprocess.check_output([lean, "--githash"]).decode().strip()
    ensure(check == LEAN, f"Expected Lean 4.34.1 at {LEAN}, got {check}")
    listing = source.work / (label + "-inputs.txt")
    listing.write_text("".join(p + "\n" for p in modules.values()), encoding="utf8", newline="\n")
    cmd = [lean, "-j1", "--run", str(RECORDS / "ParseHeaders.lean"), str(listing)]
    raw = subprocess.check_output(cmd, cwd=source.src).decode().splitlines()
    ensure(len(raw) == len(modules), "Incomplete header output")
    result = {m: json.loads(line) for m, line in zip(modules, raw)}
    (source.work / (label + "-headers.json")).write_text(json_text(result), encoding="utf8")
    return result


def reachable(root, graph):
    todo, found, external = {root}, set(), set()
    while todo:
        name = todo.pop()
        if name in found:
            continue
        if not name.startswith("OAI."):
            ensure(name.split(".", 1)[0] in ("Init", "Lean", "Std", "Mathlib"),
                   f"Unexpected import {name}")
            external.add(name)
            continue
        ensure(name in graph, f"Missing OAI import {name}")
        found.add(name)
        todo.update(i["module"] for i in graph[name]["imports"])
    return found, external


def report(source, modules, graph, interface_only):
    def read(path):
        return source.dest(path).read_text(encoding="utf8")

    ensure(read("lean/lean-toolchain").strip() == "leanprover/lean4:v4.34.1", "Wrong toolchain")
    packages = json.loads(read("lean/lake-manifest.json"))["packages"]
    ensure([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB], "Wrong Mathlib")
    result = {
        "scope": "Source hashes and Lean import headers only. No elaboration or kernel replay.",
        "commit": REV, "root_tree": TREE, "lean_commit": LEAN, "mathlib_commit": MATHLIB,
        "metadata_git_blobs": {p: source.tree[p] for p in META}, "targets": {}, "closures": {}
    }
    for name in CHALLENGES:
        config = json.loads(read(f"lean/ComparatorChallenges/{name}.json"))
        target = read(f"lean/ComparatorChallenges/{name}.lean")
        ensure(re.search(r"\bsorry\b", target), "Comparator placeholder changed")
        if not interface_only:
            solution = read(modules[config["solution_module"]])
            for theorem in config["theorem_names"]:
                decl = re.escape(theorem.rsplit(".", 1)[1])
                pattern = rf"\btheorem\s+{decl}\b"
                ensure(re.search(pattern, target) and re.search(pattern, solution),
                       f"Declaration text missing for {theorem}")
        result["targets"][name] = {
            "target_contains_sorry": True,
            "solution_module": config["solution_module"],
            "theorem_names": config["theorem_names"],
            "configured_axiom_allowlist": sorted(config["permitted_axioms"]),
            "enable_nanoda": config["enable_nanoda"]
        }
    required = INTERFACES if interface_only else INTERFACES + PROOFS
    cover, ext = set(), set()
    for suffix in required:
        mod = "OAI.NumberTheory." + suffix
        closure, imports = reachable(mod, graph)
        cover.update(closure)
        ext.update(imports)
        result["closures"][mod] = {
            "oai_modules_including_root": len(closure),
            "direct_external_module_names": len(imports),
            "git_blob": source.tree[modules[mod]]
        }
    ensure(cover == set(modules), "Index contains unreachable modules")
    digest = hashlib.sha256()
    total_bytes = 0
    raw_terms = Counter()
    for mod, path in modules.items():
        data = source.dest(path).read_bytes()
        ensure(source.tree[path] == blob_id(data), f"Changed source {path}")
        total_bytes += len(data)
        raw_terms.update(word.decode() for word in TERMS.findall(data))
        digest.update(path.encode("utf8") + b"\0" + hashlib.sha256(data).digest())
    result.update({
        "oai_modules": len(cover),
        "oai_source_bytes": total_bytes,
        "oai_content_digest_sha256": digest.hexdigest(),
        "header_json_sha256": hashlib.sha256(json_text(graph).encode("utf8")).hexdigest(),
        "external_names_by_root": dict(Counter(p.split(".", 1)[0] for p in ext)),
        "raw_word_counts_including_comments": {
            k: raw_terms[k] for k in ("sorry", "sorryAx", "admit", "axiom", "axioms",
                                      "native_decide", "unsafe", "unsafeCast", "mkSorry",
                                      "implemented_by")
        }
    })
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default="lean", help="Lean 4.34.1 executable on PATH or full path")
    cli.add_argument("--work", type=Path, default=BASE / ".work" / "upstream",
                     help="Dedicated source and Git cache directory")
    cli.add_argument("--fetch", action="store_true", help="Fetch missing public Git objects")
    cli.add_argument("--interfaces", action="store_true", help="Only the small interface slice")
    args = cli.parse_args()
    label = "interfaces" if args.interfaces else "modules"
    source = Source(args.work, args.fetch)
    modules = expand_index(source, label + ".txt")
    source.materialize(META + list(modules.values()))
    graph = headers(source, modules, args.lean, label)
    output = report(source, modules, graph, args.interfaces)
    local = source.work / (label + "-audit.json")
    local.write_text(json_text(output), encoding="utf8", newline="\n")
    print(f"Inspected {len(modules)} OAI sources. Result at {local}")
    reference = RECORDS / local.name
    if not reference.exists() or json.loads(reference.read_text(encoding="utf8")) != output:
        sys.exit("Source/header report differs from reference or reference is missing.")
    print("Report matches. This is not a kernel check.")


if __name__ == "__main__":
    main()
