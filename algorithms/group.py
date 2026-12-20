"""Checkable generators of the full rational Mordell-Weil group.

The certificate contains the rank evidence and either a bounded point-list
argument or an explicit upper bound on the index with finite exclusions.
All point coordinates in the public record refer to the input equation.
"""

from __future__ import annotations

import argparse
from math import prod
from pathlib import Path

from algorithms import mordell_weil as mw
from algorithms.euler import EulerData
from algorithms.fibers import Curve
from algorithms.numerals import decode, encode, ratio
from algorithms.rank import certificate as rank_certificate, certificate_curve, verify as verify_rank
from algorithms.regulator import regulator

VERSION = "effective-bsd-group-1"


def _require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def _point(P):
    return [ratio(P[0]), ratio(P[1])]


def _extract_basis(model, points, rank, torsion):
    """Validate independence modulo torsion and doubling without a point search."""
    _require(type(points) is list and len(points) == rank, "incorrect free rank")
    E = model.curve
    table = mw._torsion_classes(E, torsion)
    basis = []
    for pair in points:
        _require(type(pair) is list and len(pair) == 2
                 and all(type(s) is str for s in pair), "expected a rational point")
        P = model.to_reduced(pair)
        _require(not any(E.halves(E.add(P, Q)) for Q, _ in table),
                 "free basis is dependent modulo torsion and doubling")
        basis.append(P)
        table = mw._extend_classes(E, table, P, model)
    return basis


def _index_record(proof):
    return {"limit": proof.bound.index_limit, "multiplier": proof.bound.multiplier,
            "good_primes": list(proof.bound.good_primes),
            "last_test_prime": proof.last_prime, "division_fiber_count": len(proof.exact_fibers)}


def certificate(curve: Curve, rank_proof=None, *, regulator_bits=None):
    """Produce a finite record. The supplied rank proof, if any, is verified."""
    if rank_proof is None:
        rank_proof = rank_certificate(curve)
    group = mw.generators(curve, rank_proof)
    proof = group.index_proof
    method = "torsion" if group.rank == 0 else ("index" if proof else "height")
    record = {
        "format": VERSION, "rank_proof": rank_proof,
        "free_basis": [_point(P) for P in group.free_generators],
        "torsion_generators": [_point(P) for P in group.torsion_generators],
        "torsion_orders": list(group.torsion_orders), "method": method,
    }
    if method == "index":
        record["index_test"] = _index_record(proof)
    elif method == "height":
        model = mw._Model(curve)
        record["representative_coordinates"] = [
            list(group.coordinates(P)) for P in group.descent_representatives]
        record["height_limit"] = group.bounds.generation_limit
        record["small_point_coordinates"] = [
            list(group.coordinates(model.from_reduced(P)))
            for P in model.points(group.bounds.generation_limit)]
    if regulator_bits is not None:
        value = regulator(group, regulator_bits)
        record["regulator"] = {"accuracy": regulator_bits, **value._asdict()}
    return record


def _read_coordinates(row, rank, orders):
    _require(type(row) is list and len(row) == rank + len(orders)
             and all(type(k) is int for k in row), "invalid integer coordinates")
    _require(all(0 <= k < d for k, d in zip(row[rank:], orders)),
             "noncanonical torsion coordinates")
    return tuple(row)


def _verify_height(model, record, basis, torsion_generators, orders):
    """Check coverage of all doubling classes and all bounded affine points."""
    rank = len(basis)
    points = tuple(basis) + torsion_generators
    rows = record.get("representative_coordinates")
    expected = 1 << (rank + sum(d % 2 == 0 for d in orders))
    _require(type(rows) is list and len(rows) == expected, "wrong representative count")
    seen, reps = set(), []
    for row in rows:
        v = _read_coordinates(row, rank, orders)
        key = tuple(k % 2 for k in v[:rank]) + tuple(
            k % 2 for k, d in zip(v[rank:], orders) if d % 2 == 0)
        _require(key not in seen, "duplicate doubling class")
        seen.add(key)
        reps.append(mw._combine(model.curve, points, v))
    bounds = mw._bounds(model, reps)
    limit = record.get("height_limit")
    _require(type(limit) is int and limit == bounds.generation_limit,
             "height limit mismatch")
    witnesses = record.get("small_point_coordinates")
    _require(type(witnesses) is list, "missing small-point witnesses")
    count = 0
    for P in model.points(limit):
        _require(count < len(witnesses), "missing a bounded point")
        v = _read_coordinates(witnesses[count], rank, orders)
        _require(mw._combine(model.curve, points, v) == P,
                 "incorrect coordinates for a bounded point")
        count += 1
    _require(count == len(witnesses), "extra small-point witnesses")


def verify(curve: Curve, record):
    """Check a certificate and return the proven group without a basis search."""
    _require(type(record) is dict and record.get("format") == VERSION, "bad format")
    _require(type(record.get("rank_proof")) is dict, "a rank proof is required")
    rank = verify_rank(curve, record["rank_proof"])
    model = mw._Model(curve)
    bounds = mw._bounds(model)
    torsion = mw._torsion(model, bounds)
    basis = _extract_basis(model, record.get("free_basis"), rank, torsion)
    tors_original = tuple(model.from_reduced(P) for P in torsion)
    gens, orders, _ = mw._torsion_basis(curve, tors_original)
    _require(record.get("torsion_generators") == [_point(P) for P in gens],
             "torsion generators mismatch")
    proposed_orders = record.get("torsion_orders")
    _require(type(proposed_orders) is list and all(type(k) is int for k in proposed_orders)
             and proposed_orders == list(orders), "torsion orders mismatch")
    method, proof = record.get("method"), None
    allowed = {"format", "rank_proof", "free_basis", "torsion_generators",
               "torsion_orders", "method", "regulator"}
    if rank == 0:
        _require(method == "torsion", "rank zero requires the torsion method")
    elif method == "height":
        allowed.update(("representative_coordinates", "height_limit", "small_point_coordinates"))
        _verify_height(model, record, basis, tuple(model.to_reduced(P) for P in gens), orders)
    elif method == "index":
        allowed.add("index_test")
        proof, enlarged = mw._index_step(model, torsion, basis, bounds, EulerData(model.curve))
        _require(proof is not None and enlarged is None, "unresolved index divisors")
        _require(encode(record.get("index_test", {})) == encode(_index_record(proof)),
                 "index test mismatch")
    else:
        raise ValueError("unknown method for positive rank")
    _require(set(record) <= allowed, "unexpected certificate fields")
    # The verified group starts directly from the submitted full basis.
    reps = tuple(P for P, _ in mw._class_table(model.curve, torsion, basis, model))
    group = mw.MordellWeilGroup(model, basis, torsion, mw._bounds(model, reps), 1, reps, proof)
    if "regulator" in record:
        reg = record["regulator"]
        _require(type(reg) is dict and type(reg.get("accuracy")) is int
                 and all(type(k) is int for k in reg.values()), "invalid regulator record")
        value = regulator(group, reg["accuracy"])
        _require(reg == {"accuracy": reg["accuracy"], **value._asdict()},
                 "regulator mismatch")
    return group


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients", nargs="*", metavar="a", help="a1 a2 a3 a4 a6")
    files = parser.add_mutually_exclusive_group()
    files.add_argument("--output", type=Path, help="write a new group certificate")
    files.add_argument("--verify", type=Path, help="check a group certificate")
    parser.add_argument("--rank-proof", type=Path, help="reuse and verify a rank certificate")
    parser.add_argument("--regulator-bits", type=int, help="include the regulator at this accuracy")
    args = parser.parse_args()
    try:
        _require(len(args.coefficients) in (0, 5), "give five coefficients or none")
        if args.verify:
            _require(args.rank_proof is None and args.regulator_bits is None,
                     "verification uses the data in the group certificate")
            record = decode(args.verify.read_text(encoding="utf8"))
            _require(type(record) is dict, "group certificate expected")
            proof = record.get("rank_proof")
        else:
            proof = decode(args.rank_proof.read_text(encoding="utf8")) if args.rank_proof else None
        if args.coefficients:
            curve = Curve(*args.coefficients)
        else:
            _require(proof is not None, "give five coefficients or a certificate file")
            curve = certificate_curve(proof)
        if not args.verify:
            record = certificate(curve, proof, regulator_bits=args.regulator_bits)
        group = verify(curve, record)
        if args.output:
            with args.output.open("x", encoding="utf8", newline="\n") as handle:
                handle.write(encode(record))
        if args.output or args.verify:
            print("Checked rank", group.rank, "and torsion order", prod(group.torsion_orders))
        else:
            print(encode(record), end="")
    except (ValueError, ArithmeticError, TypeError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
