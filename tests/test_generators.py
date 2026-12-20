"""Regression checks for exact Mordell-Weil bases, membership and regulators."""

from copy import deepcopy
from fractions import Fraction as F
from math import gcd
import random
import unittest

from algorithms.fibers import Curve
from algorithms import group as group_cert
from algorithms.numerals import encode, decode
from algorithms import mordell_weil as mw
from algorithms.rank import certificate as rank_certificate
from algorithms.regulator import canonical_height, regulator


E37 = Curve(0, 0, 1, -1, 0)
E389 = Curve(0, 1, 1, -2, 0)
E5077 = Curve(0, 0, 1, -7, 6)
E234446 = Curve(1, -1, 0, -79, 289)


class HeightTests(unittest.TestCase):
    def test_small_primes_and_depth_fallback(self):
        E = Curve.short(-1, 0)
        refined = mw.height_bounds(E)
        coarse = mw.height_bounds(E, local_budget=0)
        self.assertEqual(refined.local_depths, ((2, 1),))
        self.assertEqual(coarse.local_depths, ((2, 3),))
        self.assertEqual((refined.duplication_loss, coarse.duplication_loss), (4, 64))
        self.assertEqual(mw.height_bounds(E37).local_depths, ((37, 0),))
        self.assertEqual(mw.height_bounds(E389).duplication_loss, 1)
        F3 = Curve(0, 0, 1, -210, 1134)
        self.assertEqual(mw.height_bounds(F3).local_depths, ((3, 1), (37, 1)))

    def test_random_translated_models(self):
        rng = random.Random(203719)
        tested = 0
        for _ in range(160):
            a1, a2, a3, a4, x, y = (rng.randint(-3, 3) for i in range(6))
            a6 = y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x
            try:
                original = Curve(a1, a2, a3, a4, a6)
            except ValueError:
                continue
            m = mw._Model(original)
            E = m.curve
            P = m.to_reduced((x, y))
            self.assertEqual(m.from_reduced(P), (x, y))
            heights = mw._bounds(m)
            f, g = m.quartics()
            R = P
            for _ in range(3):
                double = E.add(R, R)
                if R is not None:
                    X, Z = R[0].numerator, R[0].denominator
                    image = [sum(c*X**j*Z**(4-j) for j, c in enumerate(poly))
                             for poly in (f, g)]
                    self.assertEqual(max(map(abs, image)) // gcd(*image),
                                     mw._height(double))
                    product = 1
                    for prime, k in heights.local_depths:
                        product *= prime**(2*k)
                    self.assertEqual(product % gcd(*image), 0)
                self.assertLessEqual(mw._height(R)**4,
                                     heights.duplication_loss*mw._height(double))
                for S in (None, P, R, E.neg(R)):
                    lhs = mw._height(E.add(R, S))*mw._height(E.add(R, E.neg(S)))
                    self.assertLessEqual(lhs, mw._height(R)**2*mw._addition_bound(m, S))
                R = double
            tested += 1
        self.assertGreater(tested, 140)

    def test_finite_odd_fibers(self):
        model = mw._Model(E37)
        P = (F(0), F(0))
        for ell in (3, 5, 7):
            target = mw._mul(E37, P, ell)
            self.assertEqual(mw._division_point(model, ell, target), P)
            self.assertIsNone(mw._division_point(model, ell, P))
            poly = mw._odd_polynomial(model, ell)
            self.assertEqual(poly[0], ell)
            self.assertEqual(len(poly), (ell*ell+1)//2)

    def test_projective_directions(self):
        for p in (3, 5, 7, 11, 13, 59, 257):
            rows = list(mw._directions(2, p))
            self.assertEqual(rows[0], (0, 1))
            images = {(v*pow(u, -1, p)) % p for u, v in rows[1:]}
            self.assertEqual(images, set(range(p)))
            self.assertTrue(all(max(u*u, v*v) <= p for u, v in rows))


class GroupTests(unittest.TestCase):
    def test_torsion_structures(self):
        cases = [
            ((0, 0, 1, -1, 0), ()),
            ((0, 0, 0, -1, 0), (2, 2)),
            ((0, -1, 1, -10, -20), (5,)),
            ((1, 1, 1, -10, -10), (2, 4)),
            ((1, -1, 1, -3, 3), (7,)),
            ((1, 0, 1, -19, 26), (2, 6)),
            ((1, -1, 1, -14, 29), (9,)),
            ((1, -1, 1, -122, 1721), (12,)),
            ((1, 0, 0, -1070, 7812), (2, 8)),
        ]
        for coeffs, factors in cases:
            with self.subTest(coeffs=coeffs):
                E = Curve(*coeffs)
                points = mw.torsion_points(E)
                generators, orders, table = mw._torsion_basis(E, points)
                self.assertEqual(orders, factors)
                for p in points:
                    self.assertEqual(mw._combine(E, generators, table[p]), p)
                self.assertEqual(points, mw.torsion_points(E, local_budget=0))

    def test_end_to_end(self):
        for curve, rank, orders in [
            (Curve(0, -1, 1, -10, -20), 0, (5,)),
            (Curve.short(-1, 0), 0, (2, 2)),
            (E37, 1, ()), (E389, 2, ()), (E5077, 3, ()),
            (Curve.short(-25, 0), 1, (2, 2)),
        ]:
            with self.subTest(curve=curve):
                group = mw.generators(curve)
                self.assertEqual(group.rank, rank)
                self.assertEqual(group.torsion_orders, orders)
                self.assertEqual(group.saturate(group.generators).index, 1)
                for p in (None,) + group.generators + group.torsion:
                    self.assertEqual(group.point(group.coordinates(p)), p)

    def test_rank_record_is_verified(self):
        cert = rank_certificate(E37)
        self.assertEqual(mw.generators(E37, cert).rank, 1)
        cert["rank"] = 2
        with self.assertRaises(ValueError):
            mw.generators(E37, cert)

    def test_odd_index_enlargements(self):
        group = mw.from_known_rank(E37, 1)
        self.assertEqual(group.initial_index, 3)
        self.assertEqual(group.bounds.generation_limit, 1)
        P = (F(0), F(0))
        self.assertEqual(abs(group.coordinates(P)[0]), 1)
        for exponent in (3, 5, 7, 9):
            Q = mw._mul(E37, P, exponent)
            recovered = mw.from_known_rank(E37, 1, (Q,))
            self.assertEqual(recovered.initial_index, exponent)
            self.assertEqual(abs(recovered.coordinates(P)[0]), 1)

    def test_rank_two_odd_index(self):
        P, Q = (F(0), F(0)), (F(1), F(0))
        witnesses = (mw._mul(E389, P, 3), mw._mul(E389, Q, 5))
        group = mw.from_known_rank(E389, 2, witnesses)
        self.assertEqual(group.initial_index, 15)
        self.assertEqual(group.saturate((P, Q)).index, 1)
        self.assertEqual(group.saturate(witnesses).index, 15)

    def test_rank_four_at_known_rank(self):
        group = mw.from_known_rank(E234446, 4)
        self.assertEqual(group.bounds.generation_limit, 27)
        self.assertEqual(group.saturate([(6,-1), (4,3), (5,-2), (8,7)]).index, 1)
        self.assertEqual(group.coordinates(group.point((1, 0, -2, 3))), (1, 0, -2, 3))

    def test_nonminimal_and_fractional_models(self):
        for u in (F(6), F(7, 5), F(1, 11)):
            E = Curve(0, 0, u**3, -u**4, 0)
            group = mw.generators(E)
            self.assertEqual(group.rank, 1)
            self.assertEqual(group.bounds.model, (0, 0, 1, -1, 0))
            self.assertEqual(abs(group.coordinates((0, 0))[0]), 1)
            self.assertEqual(group.point(group.coordinates((u*u, F(0)))), (u*u, 0))

    def test_index_bound_instead_of_large_scan(self):
        # Cremona 5478j2. A directly justified scan bound exceeds 10^11.
        E = Curve(1, 1, 1, -139314069523, -20014366171997935)
        z = 100584737908500088430487
        P = (F(420677049090563020712028480351, z),
             F(856553150514864716025198497151944, z))
        group = mw.from_known_rank(E, 1, [P])
        self.assertGreater(group.bounds.generation_limit, 10**11)
        self.assertEqual(group.index_proof.bound.index_limit, 144)
        self.assertEqual(group.initial_index, 1)
        self.assertEqual(group.torsion_orders, (2,))

    def test_torsion_membership_and_saturation(self):
        E = Curve(1, -1, 1, 4, 6)
        group = mw.from_known_rank(E, 1)
        self.assertEqual(group.torsion_orders, (4,))
        B = group.point((6, 1))
        self.assertEqual(group.relation(group.point((12, 2)), [B]), (2,))
        self.assertFalse(group.contains(group.point((6, 0)), [B]))
        self.assertEqual(group.saturate([B]).index, 24)
        self.assertEqual(group.saturate([B, group.point((0, 2))]).index, 12)
        self.assertEqual(group.saturate([]).index, 4)
        self.assertEqual(group.relation(None, []), ())

    def test_saturated_line_and_full_lattice(self):
        group = mw.from_known_rank(E389, 2)
        line = group.saturate([group.point((6, 12)), group.point((-4, -8))])
        self.assertEqual(line.index, 2)
        self.assertTrue(group.contains(group.point((1, 2)), line.free_generators))
        self.assertFalse(group.contains(group.point((0, 1)), line.free_generators))
        H = [group.point((3, 2)), group.point((6, 6))]
        self.assertEqual(group.saturate(H).index, 6)
        target = group.point((9, 10))
        coefficients = group.relation(target, H)
        self.assertEqual(mw._combine(E389, H, coefficients), target)
        self.assertFalse(group.contains(group.point((1, 0)), H))
        with self.assertRaises(ValueError):
            group.coordinates((1, 9))


class CertificateTests(unittest.TestCase):
    def test_round_trip(self):
        for E, rank, method in [
            (Curve(0, -1, 1, -10, -20), 0, "torsion"),
            (E37, 1, "height"), (E389, 2, "height"),
            (Curve(1, -1, 1, 4, 6), 1, "height"),
            (Curve(1, -1, 0, -469, 4029), 1, "index"),
        ]:
            record = group_cert.certificate(E, regulator_bits=40)
            self.assertEqual(record["method"], method)
            checked = group_cert.verify(E, decode(encode(record)))
            self.assertEqual(checked.rank, rank)
            self.assertEqual(checked.saturate(checked.generators).index, 1)

    def test_bad_coordinates_and_missing_rows(self):
        record = group_cert.certificate(E389, regulator_bits=16)
        bad = []
        r = deepcopy(record)
        r["representative_coordinates"][0] = r["representative_coordinates"][1]
        bad.append(r)
        r = deepcopy(record)
        r["small_point_coordinates"].pop()
        bad.append(r)
        r = deepcopy(record)
        r["small_point_coordinates"][0][0] += 1
        bad.append(r)
        r = deepcopy(record)
        r["free_basis"][0] = r["free_basis"][1]
        bad.append(r)
        r = deepcopy(record)
        r["height_limit"] -= 1
        bad.append(r)
        r = deepcopy(record)
        r["regulator"]["high"] += 1
        bad.append(r)
        r = deepcopy(record)
        r["method"] = "torsion"
        bad.append(r)
        r = deepcopy(record)
        r["extra_claim"] = "wrong"
        bad.append(r)
        for altered in bad:
            with self.assertRaises(ValueError):
                group_cert.verify(E389, altered)

    def test_false_index_three_basis_rejected(self):
        record = group_cert.certificate(E37)
        # A triple is independent modulo 2, but does not generate the full group.
        triple = mw._mul(E37, (F(0), F(0)), 3)
        record["free_basis"] = [list(map(str, triple))]
        with self.assertRaises(ValueError):
            group_cert.verify(E37, record)
        record["method"] = "index"
        with self.assertRaises(ValueError):
            group_cert.verify(E37, record)

    def test_false_index_limits_and_torsion(self):
        E = Curve(1, -1, 0, -469, 4029)
        record = group_cert.certificate(E)
        self.assertEqual(record["index_test"]["limit"], 7)
        for key in record["index_test"]:
            altered = deepcopy(record)
            altered["index_test"][key] = 999
            with self.assertRaises(ValueError):
                group_cert.verify(E, altered)
        record["torsion_orders"][0] = 4
        with self.assertRaises(ValueError):
            group_cert.verify(E, record)


class RegulatorTests(unittest.TestCase):
    def test_torsion_and_rank_zero(self):
        E = Curve(1, 0, 0, -1070, 7812)
        group = mw.from_known_rank(E, 0)
        self.assertEqual(regulator(group).endpoints(), (1, 1))
        for P in group.torsion:
            self.assertFalse(canonical_height(E, P, 30).excludes_zero())

    def test_high_precision_height(self):
        cases = [
            (E37, (0, 0), "0.05111140823996884023588609975694202"),
            (Curve(0, 0, 1, -210, 1134), (6, 9), "2.174309583299785183134001975335670"),
            (Curve(1, -1, 1, -2, -26), (4, 2), "0.3060292533879585132090356477489068"),
            (Curve(1, -1, 0, -7, -3), (6, 9), "0.9315093827100115172605889833507349"),
        ]
        for E, P, expected in cases:
            lo, hi = canonical_height(E, P, 96).endpoints()
            self.assertLessEqual(lo, F(expected))
            self.assertGreaterEqual(hi, F(expected))
            self.assertLessEqual(hi-lo, F(1, 1 << 96))
            a, b = canonical_height(E, E.add(P, P), 96).endpoints()
            self.assertLessEqual(a, 4*hi)
            self.assertLessEqual(4*lo, b)

    def test_reference_regulators(self):
        # Printed values from Cremona allbsd. Allow one final decimal unit.
        for E, r, expected in [
            (E37, 1, "0.0511114082399688"),
            (E389, 2, "0.152460177943144"),
            (E5077, 3, "0.417143558758384"),
            (E234446, 4, "1.50434488827528"),
        ]:
            group = mw.from_known_rank(E, r)
            lo, hi = regulator(group, 48).endpoints()
            epsilon = F(1, 10**len(expected.split(".")[1]))
            self.assertLessEqual(lo, F(expected)+epsilon)
            self.assertGreaterEqual(hi, F(expected)-epsilon)
            self.assertLessEqual(hi-lo, F(1, 1 << 48))


if __name__ == "__main__":
    unittest.main()
