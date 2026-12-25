/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.TorsionEnumeration

open EffectiveBSD.RationalPoints

namespace EffectiveBSD.RationalPoints.TorsionExamples

open QCode

def four : Model := short (neg (lit 1)) (lit 0)
def six : Model := short (lit 0) (lit 1)
def five : Model := (lit 0,neg (lit 1),lit 1,lit 0,lit 0)
def one : Model := (lit 0,lit 0,lit 1,neg (lit 1),lit 0)
def eight : Model := (lit 0,lit 2,lit 0,neg (lit 3),lit 0)
def fractional : Model := short (frac 0 1 2) (lit 0)

-- y² = x³ − x. The four points are killed by doubling.
#guard torsionCount four == 4
#guard !(extraTorsion four)
#guard Torsion.Direct.limit four == 5

-- y² = x³ + 1 has points of orders three and six.
#guard torsionCount six == 6
#guard extraTorsion six

-- y² + y = x³ − x² and y² + y = x³ − x.
#guard torsionCount five == 5
#guard extraTorsion five
#guard torsionCount one == 1
#guard !(extraTorsion one)
#guard !(isTorsionCode one (some (lit 0,lit 0)))

-- y² = x(x−1)(x+3) has full rational two-torsion and (3,6) has order four.
#guard torsionCount eight == 8
#guard extraTorsion eight
#guard (torsionCodes eight).any (eqCode (some (lit 3,lit 6)))
#guard eqCode (addCode eight (some (lit 3,lit 6),some (lit 3,lit 6))) (some (lit 1,lit 0))
#guard eqCode (addCode eight (some (lit 1,lit 0),some (lit 1,lit 0))) none

-- y² = x³ − x/2. The input is not integral.
#guard torsionCount fractional == 2
#guard !(extraTorsion fractional)

end EffectiveBSD.RationalPoints.TorsionExamples
