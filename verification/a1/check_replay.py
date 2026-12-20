#!/usr/bin/env python3
"""Check the published records. This does not execute a proof checker."""
import csv
import gzip
import hashlib
import json
from pathlib import Path

from check_audit import check as audit

HERE = Path(__file__).resolve().parent
RECORDS = HERE / "records"


def check(test, description):
    if not test:
        raise ValueError(description)


def read(name):
    return json.loads((RECORDS / name).read_bytes())


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def main():
    evidence = read("replay.json")
    manifest = read("proof-manifest.json")
    earlier = read("result.json")
    check(evidence["upstream"] == earlier["upstream"], "wrong source revision")
    check(evidence["archive"] == {k: manifest[k] for k in ("sha256", "size")}, "archive")
    objects = manifest["objects"]
    check(evidence["index"] == objects["A1Proof.olean"], "index")
    check(evidence["originalPart0009"] == objects["A1Part0009.olean"], "original part")
    check(evidence["nativePart0009"] != evidence["originalPart0009"], "native copy")
    for name in ("PackA1.lean", "PrepareReplay.lean", "CompleteA1.lean", "InventoryA1.lean"):
        check(digest(HERE / name) == objects[name], name)
    with (RECORDS / "ranges.tsv").open(encoding="utf8") as stream:
        parts = list(csv.DictReader(stream, delimiter="\t"))
    check(len(parts) == 14 and parts[-1]["pending"] == "0", "closure")
    for i, row in enumerate(parts):
        check(row["part"] == f"A1Part{i:04d}", "part order")
        check(row["sha256"] == objects[row["part"] + ".olean"], row["part"])
    size = evidence["declarations"]
    check(size == earlier["declarations"] == 451394, "declaration count")
    repeated = sum(row.startswith("Identical repeated theorem ") for row in
                   (RECORDS / "attached.txt").read_text(encoding="utf8").splitlines())
    items = sum(int(row["declarations"]) for row in parts)
    check(repeated == 44 and items == 451437 and items - repeated + 1 == size,
          "repeated theorem records and the index")
    check(evidence["theorems"] == earlier["theorems"] == 347388, "theorem count")
    expected = size - evidence["constructors"] - evidence["recursors"] - evidence["extraMutual"]
    check(expected == evidence["expectedAdditions"] == 438803, "declaration additions")
    check(len(earlier["axioms"]) == 3, "number of axiom reports")
    for name, axioms in earlier["axioms"].items():
        check(sorted(axioms) == ["Classical.choice", "Quot.sound", "propext"], name)
    runs = evidence["runs"]
    for key, run in runs.items():
        check(run["exit"] == 0 and run["index"] == evidence["index"], key)
        file = RECORDS / run["transcriptFile"]
        check(digest(file) == run["transcriptSHA256"], str(file))
    check(runs["lean4lean-fresh"]["input"] == "original", "independent input")
    check(evidence["bundleAudit"] == digest(HERE / "BundleAudit.lean"), "audit source")
    printed = (RECORDS / "bundle-axioms.txt").read_text(encoding="utf8")
    check(audit(printed) == earlier["axioms"], "axioms printed from original proof files")
    check("congruent_of_mod8_of_lower OAI.NumberTheory.BSD.rankLowerBound h" in printed,
          "printed application")
    native = runs["stock-two"]
    check(native["input"] == "two adjusted unfolding hints", "native input")
    check(native["command"] == "leanchecker --fresh -v A1Proof", "native invocation")
    check((RECORDS / native["transcriptFile"]).read_text(encoding="utf8").splitlines()
          == ["replaying A1Proof with --fresh"], "native replay")
    check(evidence["changedHints"] == {n: ["abbrev", "regular 1"] for n in
          ("NormedField.toMetricSpace", "MetricSpace.toPseudoMetricSpace")}, "adjustments")
    check(runs["lean4lean-fresh"]["command"] == "lean4lean --fresh A1Proof", "original replay")
    target = evidence["target"]
    check(target["source"] == digest(HERE / "Target.lean"), "statement")
    check(target["checker"] == digest(HERE / "CheckTarget.lean"), "statement check")
    check(target["initDeclarations"] == 1932 and runs["target-check"]["input"] == "original",
          "Init comparisons")
    check((RECORDS / "check-target.txt").read_text().splitlines() == [
        "Compared 1932 declarations from Init.", "Kernel check succeeded for A1TypeCheck",
        "Kernel check succeeded for A1BodyCheck"], "statement check output")
    lines = (RECORDS / "lean4lean.txt").read_text(encoding="utf8").splitlines()
    check(lines[-1] == f"checked {expected} declarations", "Lean4Lean transcript")
    with (RECORDS / "proof-edges.tsv").open(encoding="utf8") as stream:
        rows = list(csv.reader(stream, delimiter="\t"))[1:]
    root = "EffectiveBSD.congruent_of_mod8"
    direct = {child for parent, child in rows if parent == root}
    check(len(rows) == 19 and direct == {root + "_of_lower", "OAI.NumberTheory.BSD.rankLowerBound"},
          "proof edges")
    trace = evidence["tracedReplay"]
    compressed = RECORDS / "replay-trace.txt.gz"
    check(trace["exit"] == 0 and digest(compressed) == trace["compressedSHA256"], "trace")
    raw = gzip.decompress(compressed.read_bytes())
    check(hashlib.sha256(raw).hexdigest() == trace["transcriptSHA256"], "trace contents")
    last = raw.splitlines()[-2:]
    check(last[0].endswith(b" 0 EffectiveBSD.congruent_of_mod8"), "target visit")
    check(last[1].decode("ascii") == trace["result"], "completion message")
    check(trace["result"] == "Replayed 451394 declarations with 9342 generated recursors",
          "replayed inventory")
    notice = b". Adapted for the A1 audit with visit logging and a comparison driver."
    source = (HERE / "ReplayTrace.lean").read_bytes().replace(notice, b"", 1)
    check(hashlib.sha256(source).hexdigest() == trace["driverSHA256WithoutNotice"], "driver")
    extra = read("interchange.json")
    check(extra["lean"] == evidence["lean"] and extra["index"] == evidence["index"], "input")
    check(extra["driver"] == digest(HERE / "ExchangeA1.lean"), "interchange source")
    export = extra["export"]
    check(export["exit"] == 0 and export["added"] == trace["extraModule"], "recursor module")
    optional = read("extra-manifest.json")
    check(optional["module"] == export["added"] and optional["imports"] == ["A1Proof"]
          and optional["recursors"] == extra["extraRecursors"], "optional module")
    check(extra["extraRecursors"] == 9342 and export["total"] == size + 9342, "recursors")
    check(export["count"] == expected and export["theorems"] == evidence["theorems"], "export")
    check(sorted(extra["axioms"]) == ["Classical.choice", "Quot.sound", "propext"], "axiom list")
    results = {"read": "Round trip matched 460736 declarations including 347388 theorems.",
               "graph": "acyclic: 16 modules, 15 import edges",
               "nanoda": "Checked 460736 declarations with no errors",
               "con-olean": "accepted 438803 declarations (--verified)",
               "con-json": "accepted 438803 declarations (--verified)"}
    options = extra["nanodaOptions"]
    check(options["permitted_axioms"] == extra["axioms"] and options["unpermitted_axiom_hard_error"],
          "Nanoda axiom restrictions")
    nanoda = (RECORDS / "nanoda.txt").read_text(encoding="utf8").splitlines()
    check(sorted(line.split()[1].split(".{")[0] for line in nanoda if line.startswith("axiom "))
          == sorted(extra["axioms"]), "Nanoda axioms")
    check(set(results) == set(extra["runs"]), "checker list")
    for key, marker in results.items():
        meta = extra["runs"][key]
        report = RECORDS / meta["publicationFile"]
        check(meta["exit"] == 0 and meta["index"] == evidence["index"], key)
        check(meta["publishedSHA256"] == digest(report), report.name)
        check(marker in report.read_text(encoding="utf8"), report.name)
    check(extra["runs"]["read"]["binary"] == export["binary"], "interchange round trip")
    check(extra["runs"]["graph"]["binary"] == extra["runs"]["con-json"]["binary"], "con-leche")
    check(extra["runs"]["graph"]["binary"] == extra["runs"]["con-olean"]["binary"],
          "direct con-leche executable")
    merged = (RECORDS / "con-leche-olean.txt").read_text(encoding="utf8")
    check("loaded 16 modules (100%), 460780 constants" in merged and
          "checking the blocks of 460736 constants" in merged, "direct checker inventory")
    print(f"Matched both Init statement checks and {len(results)} interchange records.")
    print(f"Matched 14 proof parts, {len(rows)} selected proof edges and {expected} additions.")
    print("Record check only. Run verify_parts.py for a fresh replay.")


if __name__ == "__main__":
    main()
