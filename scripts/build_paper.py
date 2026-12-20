"""Build the manuscript using pdfLaTeX in a clean temporary directory."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    src = ROOT / "paper" / "EffectiveBSD.tex"
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797724800")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / src.name).write_bytes(src.read_bytes())
        for i in range(1, 4):
            run = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-file-line-error", "-halt-on-error", src.name],
                env=env, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                raise SystemExit(run.stdout.decode(errors="replace")[-2200:])
            print("pdfLaTeX pass", i, "complete")
        log = (work / "EffectiveBSD.log").read_text("utf8", errors="replace")
        issues = re.findall(
            r"^.*(?:Warning:|Overfull|Underfull|Missing character:|undefined references).*$",
            log, re.M)
        if issues:
            raise SystemExit("\n".join(issues))
        data = (work / "EffectiveBSD.pdf").read_bytes()
        if not data.startswith(b"%PDF-"):
            raise SystemExit("no output PDF")
        src.with_suffix(".pdf").write_bytes(data)
        print("Wrote", len(data), "bytes with no final-pass warnings or box diagnostics.")


if __name__ == "__main__":
    main()
