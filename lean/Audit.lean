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

/- Analytic decision, codes, local coefficients and Kummer theory. -/
#check EffectiveBSD.A3.central_enclosures
#check EffectiveBSD.A3.central_truncation
#check EffectiveBSD.A3.semidecision
#check EffectiveBSD.computable_congruent_of_central_criterion
#check EffectiveBSD.computable_congruent_direct_of_bsd
#check EffectiveBSD.computable_congruent_of_bsd
#check EffectiveBSD.RationalPoints.repaired_surjective
#check EffectiveBSD.RationalPoints.points_surjective
#check EffectiveBSD.RationalPoints.D_iff
#check EffectiveBSD.RationalPoints.computable_D
#check EffectiveBSD.RationalPoints.computable_twoCard
#check EffectiveBSD.GoodEuler.localPolynomial_good
#check EffectiveBSD.GoodEuler.prim_goodCoeff
#check EffectiveBSD.GoodEuler.goodCoeff_eulerProduct
#check SAV.AbVar.pointSel_eq_zero
#check SAV.AbVar.toSha_eq_zero
#check SAV.AbVar.mem_range_toSha
#check EffectiveBSD.Kummer.card_sel
#check EffectiveBSD.Kummer.rank_iff_threshold
#check EffectiveBSD.Kummer.step_sound
#check EffectiveBSD.Kummer.computable_rank_primary
#check EffectiveBSD.Kummer.affine_fg_of_upper
#check EffectiveBSD.Kummer.computable_code_rank_of_windows
#check EffectiveBSD.Kummer.computable_code_rank_of_selmer

#print axioms EffectiveBSD.A3.central_truncation
#print axioms EffectiveBSD.A3.scaled_center
#print axioms EffectiveBSD.A3.gaussLambda_central
#print axioms EffectiveBSD.A3.approx_value
#print axioms EffectiveBSD.A3.value_eq
#print axioms EffectiveBSD.A3.central_enclosures
#print axioms EffectiveBSD.A3.semidecision
#print axioms EffectiveBSD.computable_congruent_of_central_criterion
#print axioms EffectiveBSD.computable_congruent_direct_of_bsd
#print axioms EffectiveBSD.exists_centralExclusion
#print axioms EffectiveBSD.computable_congruent_of_bsd
#print axioms EffectiveBSD.RationalPoints.prim_repair
#print axioms EffectiveBSD.RationalPoints.repaired_surjective
#print axioms EffectiveBSD.RationalPoints.points_surjective
#print axioms EffectiveBSD.RationalPoints.prim_pointCode
#print axioms EffectiveBSD.RationalPoints.Represents.add
#print axioms EffectiveBSD.RationalPoints.Quartic.exists_index
#print axioms EffectiveBSD.RationalPoints.half_abscissa
#print axioms EffectiveBSD.RationalPoints.ordinate_cases
#print axioms EffectiveBSD.RationalPoints.halfTest_iff
#print axioms EffectiveBSD.RationalPoints.D_iff
#print axioms EffectiveBSD.RationalPoints.computable_D
#print axioms EffectiveBSD.RationalPoints.twoCount_eq
#print axioms EffectiveBSD.RationalPoints.computable_twoCard
#print axioms EffectiveBSD.GoodEuler.prim_integralize
#print axioms EffectiveBSD.GoodEuler.integralize_eq
#print axioms EffectiveBSD.GoodEuler.integralize_delta_ne
#print axioms EffectiveBSD.GoodEuler.prim_excluded
#print axioms EffectiveBSD.GoodEuler.excluded_iff
#print axioms EffectiveBSD.GoodEuler.prim_pointCount
#print axioms EffectiveBSD.GoodEuler.prim_traceCode
#print axioms EffectiveBSD.GoodEuler.pointCount_eq
#print axioms EffectiveBSD.GoodEuler.traceCode_eq
#print axioms EffectiveBSD.GoodEuler.integral_change
#print axioms EffectiveBSD.GoodEuler.good_card
#print axioms EffectiveBSD.GoodEuler.localPolynomial_good
#print axioms EffectiveBSD.GoodEuler.prim_goodCoeff
#print axioms EffectiveBSD.GoodEuler.goodCoeff_eulerProduct
#print axioms SAV.AbVar.pointSel_eq_zero
#print axioms SAV.AbVar.toSha_eq_zero
#print axioms SAV.AbVar.mem_range_toSha
#print axioms SAV.AbVar.kummerQuot_injective
#print axioms EffectiveBSD.Kummer.index_multiples
#print axioms EffectiveBSD.Kummer.card_sel_exact
#print axioms EffectiveBSD.Kummer.card_sel
#print axioms EffectiveBSD.Kummer.finite_sel
#print axioms EffectiveBSD.Kummer.rank_isLeast
#print axioms EffectiveBSD.Kummer.rank_isLeast_dyadic
#print axioms EffectiveBSD.Kummer.prime_dimension
#print axioms EffectiveBSD.Kummer.selBound_eq_dimension
#print axioms EffectiveBSD.Kummer.dimension_eq_rank_of_not_dvd
#print axioms EffectiveBSD.Kummer.rank_isLeast_dimensions
#print axioms EffectiveBSD.Kummer.certificate_sound
#print axioms EffectiveBSD.Kummer.certificate_complete
#print axioms EffectiveBSD.Kummer.rank_iff_certificate
#print axioms EffectiveBSD.Kummer.threshold_sound
#print axioms EffectiveBSD.Kummer.coarse_threshold_sound
#print axioms EffectiveBSD.Kummer.threshold_complete
#print axioms EffectiveBSD.Kummer.rank_iff_threshold
#print axioms EffectiveBSD.Kummer.rank_iff_coarse_threshold
#print axioms EffectiveBSD.Kummer.level_sound
#print axioms EffectiveBSD.Kummer.level_complete
#print axioms EffectiveBSD.Kummer.rank_iff_dyadic_of_inputs
#print axioms EffectiveBSD.Kummer.rank_iff_seen_of_inputs
#print axioms EffectiveBSD.Kummer.primary_eq_of_plateau
#print axioms EffectiveBSD.Kummer.primary_eq_of_gap
#print axioms EffectiveBSD.Kummer.killed_growth
#print axioms EffectiveBSD.Kummer.card_sel_one
#print axioms EffectiveBSD.Kummer.step_primary
#print axioms EffectiveBSD.Kummer.step_sound
#print axioms EffectiveBSD.Kummer.step_complete
#print axioms EffectiveBSD.Kummer.step_seen_complete
#print axioms EffectiveBSD.Kummer.rank_primary_iff_step_of_inputs
#print axioms EffectiveBSD.Kummer.rank_ge_iff_separate
#print axioms EffectiveBSD.Kummer.initialClasses_exhaust
#print axioms EffectiveBSD.Kummer.distinctCount_initialClasses
#print axioms EffectiveBSD.Kummer.computable_initialClasses
#print axioms EffectiveBSD.Kummer.sel_order_growth
#print axioms EffectiveBSD.Kummer.sel_order_stable
#print axioms EffectiveBSD.Kummer.models_dyadic
#print axioms EffectiveBSD.Kummer.models_dyadic_of_inputs
#print axioms EffectiveBSD.Kummer.search_eq_rank_of_inputs
#print axioms EffectiveBSD.Kummer.computable_rank_of_inputs
#print axioms EffectiveBSD.Kummer.computable_rank_of_division
#print axioms EffectiveBSD.Kummer.computable_affine_rank_of_selmer
#print axioms EffectiveBSD.Kummer.order_eq_affine_rank
#print axioms EffectiveBSD.Kummer.positive_affine_rank_iff
#print axioms EffectiveBSD.Kummer.positive_affine_rank_of_sign
#print axioms EffectiveBSD.Kummer.rank_isLeast_derivative
#print axioms EffectiveBSD.Kummer.affine_rank_iff_certificate
#print axioms EffectiveBSD.Kummer.affine_rank_iff_stage
#print axioms EffectiveBSD.Kummer.computable_affine_rank_of_tests
#print axioms EffectiveBSD.Kummer.primrec_natLog
#print axioms EffectiveBSD.Kummer.primrec_primeStep
#print axioms EffectiveBSD.Kummer.stepInput_iff
#print axioms EffectiveBSD.Kummer.stepInput_sound
#print axioms EffectiveBSD.Kummer.stepInput_complete
#print axioms EffectiveBSD.Kummer.computable_rank_primary
#print axioms EffectiveBSD.Kummer.primrec_detects
#print axioms EffectiveBSD.Kummer.detects_iff
#print axioms EffectiveBSD.Kummer.computable_affine_rank_of_estimates
#print axioms EffectiveBSD.Kummer.separate_le_of_rank_le
#print axioms EffectiveBSD.Kummer.finite_quotient_of_rank_le
#print axioms EffectiveBSD.Kummer.affine_fg_of_rank_le
#print axioms EffectiveBSD.Kummer.affine_fg_of_upper
#print axioms EffectiveBSD.Kummer.affine_fg_of_bsd
#print axioms EffectiveBSD.Kummer.computable_affine_rank_of_isLeast
#print axioms EffectiveBSD.Kummer.primrec_excludes
#print axioms EffectiveBSD.Kummer.excludes_iff
#print axioms EffectiveBSD.Kummer.excludes_eventually_iff
#print axioms EffectiveBSD.Kummer.completionFactor_at_one
#print axioms EffectiveBSD.Kummer.rank_isLeast_completed_derivative
#print axioms EffectiveBSD.Kummer.computable_affine_rank_of_windows
#print axioms EffectiveBSD.Kummer.codeRank_of_valid
#print axioms EffectiveBSD.Kummer.codeRank_ofCurve
#print axioms EffectiveBSD.Kummer.computable_code_classes
#print axioms EffectiveBSD.Kummer.computable_code_rank_of_estimates
#print axioms EffectiveBSD.Kummer.computable_code_rank_of_windows
#print axioms EffectiveBSD.Kummer.computable_code_rank_of_selmer

section
open EffectiveBSD.Kummer
example : distinctCount (fun _ => true) 0 = 0 := by decide
example : distinctCount (fun _ => true) 6 = 1 := by decide
example : distinctCount (fun ij => ij.1 % 3 == ij.2 % 3) 7 = 3 := by decide
example : analyticAccept (false, 1, 0, 1) = none := by decide
example : analyticAccept (true, 4, 2, 15) = none := by decide
example : analyticAccept (true, 4, 2, 16) = some 2 := by decide
example : analyticStage 4 (fun _ => 16) (fun _ => true)
    (Nat.pair 2 (Nat.pair 1 5)) = some 2 := by
  simp only [analyticStage, Nat.unpair_pair]
  decide
example : primeStep (2, 0, 1, 1, 1, 1, 2) = none := by decide
example : primeStep (2, 0, 1, 1, 2, 1, 2) = some (1, 1) := by decide
example : primeStep (3, 1, 1, 1, 3, 27, 81) = some (1, 9) := by decide
example : detects 1 = false := by decide
example : detects 2 = true := by decide
example : excludes ((1, 0), (3, 0), 4) = true := by decide
example : excludes ((0, 3), (0, 1), 4) = true := by decide
example : excludes ((0, 1), (3, 0), 4) = false := by decide
end

#print EffectiveBSD.Executable.solve
#check EffectiveBSD.Executable.solve_iff
#check EffectiveBSD.Executable.solve_eq
#print axioms EffectiveBSD.Executable.piApprox_err
#print axioms EffectiveBSD.Executable.expPi_rep
#print axioms EffectiveBSD.Executable.finiteDisk_rep
#print axioms EffectiveBSD.Executable.enclosure_err
#print axioms EffectiveBSD.Executable.test_iff
#print axioms EffectiveBSD.Executable.positive_iff
#print axioms EffectiveBSD.Executable.loop_hit
#print axioms EffectiveBSD.Executable.stage_terminates
#print axioms EffectiveBSD.Executable.checked_iff
#print axioms EffectiveBSD.Executable.solve_eq
#print axioms EffectiveBSD.Executable.solve_iff
#print axioms EffectiveBSD.Executable.solve_false_iff
#print axioms EffectiveBSD.Executable.test_spec
#print axioms EffectiveBSD.Executable.stage_correct
