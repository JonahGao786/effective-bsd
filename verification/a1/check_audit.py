#!/usr/bin/env python3
"""Check the three reports produced by Lean in AuditA1.lean.

This checks a transcript. Re-run Lean and the proof-object checks to establish
that it describes the supplied code and its actual proof dependencies.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

LOWER = "OAI.NumberTheory.BSD.rankLowerBound"
BRIDGE = "EffectiveBSD.congruent_of_mod8_of_lower"
RESULT = "EffectiveBSD.congruent_of_mod8"
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
REPORT = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
BAD = re.compile(r"\b(?:sorryAx|sorry|admit|native_decide|PANIC)\b|uncaught exception|error(?:\([^)]+\))?:")


def check(text: str) -> dict[str, list[str]]:
    bad = BAD.search(text)
    if bad:
        raise ValueError(f"unexpected diagnostic {bad[0]}")
    found = {}
    for decl, joined in REPORT.findall(text):
        if decl in found:
            raise ValueError(f"duplicate report for {decl}")
        vals = [v.strip() for v in joined.split(",") if v.strip()]
        if len(vals) != len(set(vals)) or set(vals) != ALLOWED:
            raise ValueError(f"inspect changed axiom set for {decl} {vals}")
        found[decl] = sorted(vals)
    if set(found) != {LOWER, BRIDGE, RESULT}:
        raise ValueError(f"unexpected axiom reports {sorted(found)}")
    compact = " ".join(text.split())
    # Lean itself also checks the explicit quantified rational-triangle type.
    for name in (LOWER, RESULT):
        if not re.search(r"\btheorem\s+" + re.escape(name) + r"(?=\s|\{|\()", compact):
            raise ValueError(f"missing printed theorem {name}")
    if not re.search(r"\bdef\s+EffectiveBSD\.CongruentNumber\s*:", compact):
        raise ValueError("missing printed congruent-number definition")
    if not re.search(r"\bdef\s+OAI\.NumberTheory\.BSD\.Lower\s*:", compact):
        raise ValueError("missing printed lower-bound definition")
    return found


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python check_audit.py <Lean transcript>")
    for name, axioms in check(Path(sys.argv[1]).read_text(encoding="utf-8-sig")).items():
        print(name, ", ".join(axioms))


if __name__ == "__main__":
    main()
