"""Cross-check Lean execution against direct signed boxes and independent Python code."""
from pathlib import Path
from math import isqrt
from hashlib import sha256
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from algorithms.congruent import analyze


def histogram(limit, weights):
    a,b,c = weights
    bx, by, bz = [isqrt(limit // k) for k in weights]
    bins = [0] * (limit + 1)
    for x in range(-bx, bx + 1):
        for y in range(-by, by + 1):
            for z in range(-bz, bz + 1):
                t = a*x*x + b*y*y + c*z*z
                if t <= limit:
                    bins[t] += 1
    return bins


def main():
    nmax = 999
    if not __debug__:
        raise RuntimeError("run without -O to enable assertions")
    if len(sys.argv) != 2:
        raise SystemExit("supply the transcript from lean/Evaluate.lean")
    path = Path(sys.argv[1])
    boxes = [histogram(nmax, v) for v in [(2,1,32),(2,1,8),(8,2,64),(8,2,16)]]
    lines = path.read_text(encoding="utf-8-sig").splitlines()
    rows = [s for s in lines if s.partition(",")[0].isdigit()]
    assert len(rows) == nmax + 1
    for n,row in enumerate(rows):
        counts = tuple(B[n] for B in boxes)
        if n == 0:
            r, s, coeff, dec = 0, 1, 1, False
        else:
            result = analyze(n)
            r,s,coeff,dec = result.squarefree,result.scale,result.coefficient,result.congruent
        expected = ",".join(map(str, (n,r,s,*counts,coeff,str(dec).lower())))
        assert row == expected,(n,row,expected)
    print("exact_signed_counts_matched",4 * len(rows))
    print("square_reduced_answers_matched",nmax)
    print("zero_convention_checked",True)
    print("lf_rows_sha256",sha256(("\n".join(rows)+"\n").encode()).hexdigest())


if __name__ == "__main__":
    main()
