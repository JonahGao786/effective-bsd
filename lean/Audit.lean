import EffectiveBSD

/- Print definitions and the exact types of the effective interfaces. -/
#print EffectiveBSD.CongruentNumber
#print EffectiveBSD.SquarefreeCriterion
#print EffectiveBSD.Descent.Models
#print OAI.NumberTheory.EllipticRank.pointRank
#print OAI.NumberTheory.EllipticRank.localFactor
#print OAI.NumberTheory.EllipticRank.IsLFunction
#print OAI.NumberTheory.BSD.Lower
#print OAI.NumberTheory.BSD.MainStatement
#print EffectiveBSD.TunnellVanishing
#print EffectiveBSD.CentralExclusion
#check EffectiveBSD.congruent_iff_rank
#check EffectiveBSD.CM.euler_product
#check EffectiveBSD.congruent_curve_central_zero
#check EffectiveBSD.congruent_of_mod8_of_lower
#check EffectiveBSD.congruent_iff_central
#check EffectiveBSD.computable_congruent_of_vanishing
#check EffectiveBSD.re_congruent
#check EffectiveBSD.computable_congruent_of_centralExclusion
#check EffectiveBSD.tunnellA_eq_ncard
#check EffectiveBSD.tunnellB_eq_ncard
#check EffectiveBSD.tunnellC_eq_ncard
#check EffectiveBSD.tunnellD_eq_ncard
#check EffectiveBSD.computable_tunnellDecision
#check EffectiveBSD.tunnellDecision_eq_true_of_mod8
#check EffectiveBSD.computable_congruent_of_criterion
#check EffectiveBSD.Descent.computable_rank
#check EffectiveBSD.Descent.sums_of_accepts
#check EffectiveBSD.Descent.generation_bound

#print axioms EffectiveBSD.squareScale_pos
#print axioms EffectiveBSD.squarefreePart_mul_sq
#print axioms EffectiveBSD.squarefree_squarefreePart
#print axioms EffectiveBSD.squarefreePart_mod8_eq
#print axioms EffectiveBSD.primrec_squareScale
#print axioms EffectiveBSD.primrec_squarefreePart
#print axioms EffectiveBSD.ternaryCount_eq_ncard
#print axioms EffectiveBSD.tunnellA_eq_ncard
#print axioms EffectiveBSD.tunnellB_eq_ncard
#print axioms EffectiveBSD.tunnellC_eq_ncard
#print axioms EffectiveBSD.tunnellD_eq_ncard
#print axioms EffectiveBSD.primrec_ternaryCount
#print axioms EffectiveBSD.primrec_tunnellDecision
#print axioms EffectiveBSD.computable_tunnellDecision
#print axioms EffectiveBSD.odd_form_residues
#print axioms EffectiveBSD.even_form_residues
#print axioms EffectiveBSD.tunnellAB_zero
#print axioms EffectiveBSD.tunnellCD_zero
#print axioms EffectiveBSD.tunnellDecision_eq_true_of_mod8
#print axioms EffectiveBSD.signedThetaSum_eq
#print axioms EffectiveBSD.twice_tunnellCoefficient_odd
#print axioms EffectiveBSD.twice_tunnellCoefficient_even
#print axioms EffectiveBSD.tunnellDecision_eq_true_iff_coefficient_zero
#print axioms EffectiveBSD.signedThetaSum_eq_twice_thetaCoefficient
#print axioms EffectiveBSD.tunnellCoefficient_odd
#print axioms EffectiveBSD.tunnellCoefficient_two_mul
#print axioms EffectiveBSD.not_congruent_zero
#print axioms EffectiveBSD.congruent_mul_sq_iff
#print axioms EffectiveBSD.congruent_iff_squarefreePart
#print axioms EffectiveBSD.decision_iff
#print axioms EffectiveBSD.computable_congruent_of_criterion
#print axioms EffectiveBSD.congruent_of_mod8_of_criterion
#print axioms EffectiveBSD.first_spec
#print axioms EffectiveBSD.computable_of_stages
#print axioms EffectiveBSD.Descent.squeeze
#print axioms EffectiveBSD.Descent.accepts_full
#print axioms EffectiveBSD.Descent.hit_sound
#print axioms EffectiveBSD.Descent.hit_full
#print axioms EffectiveBSD.Descent.Models.sound
#print axioms EffectiveBSD.Descent.Models.eventually
#print axioms EffectiveBSD.Descent.Models.search_eq
#print axioms EffectiveBSD.Descent.primrec_hit
#print axioms EffectiveBSD.Descent.computable_rank
#print axioms EffectiveBSD.Descent.two_summands
#print axioms EffectiveBSD.Descent.sums_of_accepts
#print axioms EffectiveBSD.Descent.generation_bound

#print axioms CongruentTorsion.isOfFinAddOrder_iff
#print axioms CongruentTorsion.isOfFinAddOrder_some_iff
#print axioms ZInQ.Contrib.functionalEquation5
#print axioms ZInQ.Contrib.HeckeFE.cdFourier_even
#print axioms ZInQ.Contrib.HeckeFE.cdFourier_seven
#print axioms EffectiveBSD.congruentCurve_discriminant
#print axioms EffectiveBSD.congruentCurve_isElliptic
#print axioms EffectiveBSD.congruent_iff_signed
#print axioms EffectiveBSD.congruent_iff_infinite_order
#print axioms EffectiveBSD.congruent_iff_rank
#print axioms EffectiveBSD.computable_congruent_of_rank
#print axioms EffectiveBSD.congruent_iff_witness
#print axioms EffectiveBSD.checkTriangle_iff
#print axioms EffectiveBSD.primrec_checkTriangle
#print axioms EffectiveBSD.re_congruent
#print axioms EffectiveBSD.race_correct
#print axioms EffectiveBSD.race_terminates
#print axioms EffectiveBSD.race_iff
#print axioms EffectiveBSD.computable_race
#print axioms EffectiveBSD.computable_congruent_of_negative
#print axioms EffectiveBSD.congruent_iff_central
#print axioms EffectiveBSD.congruent_of_negative_sign
#print axioms EffectiveBSD.congruent_of_residue_from_vanishing
#print axioms EffectiveBSD.squarefreeCriterion_of_vanishing
#print axioms EffectiveBSD.computable_congruent_of_vanishing
#print axioms EffectiveBSD.CM.central_vanishing
#print axioms EffectiveBSD.CM.exists_central_zero
#print axioms EffectiveBSD.CM.PadicModel.localPolynomial_eq
#print axioms EffectiveBSD.CM.localFactor_eq
#print axioms EffectiveBSD.CM.euler_product
#print axioms EffectiveBSD.CM.isLFunction_iff
#print axioms EffectiveBSD.CM.central_vanishing_OAI
#print axioms EffectiveBSD.CM.exists_central_zero_OAI
#print axioms EffectiveBSD.congruent_curve_central_zero
#print axioms EffectiveBSD.congruent_of_mod8_of_lower
#print axioms EffectiveBSD.congruent_of_mod8_of_bsd
#print axioms EffectiveBSD.computable_analyticNegative
#print axioms EffectiveBSD.analyticNegative_iff
#print axioms EffectiveBSD.analyticNegative_spec
#print axioms EffectiveBSD.computable_congruent_of_centralExclusion

open EffectiveBSD
#eval [1, 5, 6, 7, 12, 24, 34, 41, 45, 218].map tunnellDecision
#eval (tunnellC 34, tunnellD 34, tunnellC 218, tunnellD 218)

private def synthetic : Descent.Data := ⟨2, fun _ => 4, fun i => 2 ^ (i + min 1 i)⟩
#eval synthetic.search (by exact ⟨1, by decide⟩)
#eval Descent.hit 1 3 256 1024
#eval Descent.hit 1 2 256 1024
