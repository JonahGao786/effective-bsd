/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
/-
Computational smoke checks for the rational group implementation.
No executable check is used as a theorem proof.
-/
import EffectiveBSD.RationalPoints.FiberSearch
import EffectiveBSD.RationalPoints.TwoCard

open EffectiveBSD.RationalPoints EffectiveBSD.RationalPoints.QCode

namespace EffectiveBSD.RationalPoints.CheckedExamples

def shortExample : Model := short (neg (lit 1)) (lit 1)

def longExample : Model := (lit 0, lit 0, lit 1, neg (lit 1), lit 0)

def index (x y : QCode) : ℕ := Encodable.encode (some (x,y) : PCode)

def infinity : ℕ := Encodable.encode (none : PCode)

#guard valid shortExample
#guard valid longExample
#guard !(valid (short (lit 0) (lit 0)))
#guard repair (short (lit 0) (lit 0)) == standard
#guard repair longExample == longExample

-- y² = x³ - x has three nonidentity points killed by 2.
#guard twoCount standard == 4
#guard twoCount (short (lit 1) (lit 0)) == 2
#guard twoCount shortExample == 1
#guard twoCount longExample == 1

-- On y² = x³ - x + 1, the double of (1,1) is (-1,1).
#guard D shortExample (index (neg (lit 1)) (lit 1), infinity)
#guard !(D shortExample (index (lit 0) (lit 1), infinity))
#guard eqCode (diffCode shortExample (index (lit 1) (lit 1), index (lit 1) (neg (lit 1))))
  (some (neg (lit 1), lit 1))
#guard D shortExample (index (lit 0) (lit 1), index (lit 0) (lit 1))

-- On y² + y = x³ - x, the double of (0,0) is (1,0).
#guard D longExample (index (lit 1) (lit 0), infinity)
#guard D longExample (index (lit 0) (lit 0), index (lit 0) (neg (lit 1)))

-- Equal rationals with different encodings, and an invalid affine code.
#guard D longExample (index (frac 2 0 2) (lit 0), index (lit 1) (lit 0))
#guard D longExample (index (lit 5) (lit 2), infinity)

end EffectiveBSD.RationalPoints.CheckedExamples
