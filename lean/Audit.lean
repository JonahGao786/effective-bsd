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

#print OAI.NumberTheory.RankCircuits.XL.Modularity
#print EffectiveBSD.Kummer.codeRank
#check EffectiveBSD.Level.boundedModularity
#check EffectiveBSD.Level.level_dvd_sharp
#check EffectiveBSD.Level.boundedModularitySharp
#check EffectiveBSD.computable_code_rank
#check EffectiveBSD.rank_algorithm
#check EffectiveBSD.computable_angle
#check EffectiveBSD.computable_fujiwara
#check EffectiveBSD.rational_sides_algorithm
#print axioms EffectiveBSD.GoodEuler.prim_omittedList
#print axioms EffectiveBSD.GoodEuler.mem_omittedPrimes
#print axioms EffectiveBSD.GoodEuler.computable_goodCoeff
#print axioms EffectiveBSD.GoodEuler.goodCoeff_spec
#print axioms EffectiveBSD.GoodEuler.goodCoeff_bound
#print axioms EffectiveBSD.GoodEuler.incomplete_summable
#print axioms EffectiveBSD.GoodEuler.incomplete_hasProd
#print axioms EffectiveBSD.GoodEuler.localDenom_analytic
#print axioms EffectiveBSD.GoodEuler.localDenom_ne_zero
#print axioms EffectiveBSD.GoodEuler.corrected_analytic
#print axioms EffectiveBSD.GoodEuler.corrected_central_order
#print axioms EffectiveBSD.GoodEuler.corrected_eq_series
#print axioms EffectiveBSD.GoodEuler.goodCoeff_continuation
#print axioms EffectiveBSD.GoodEuler.not_additive_of_unit_c₄
#print axioms EffectiveBSD.GoodEuler.not_additive_of_c₄
#print axioms EffectiveBSD.GoodEuler.prim_rawSemistable
#print axioms EffectiveBSD.GoodEuler.rawSemistable_iff
#print axioms EffectiveBSD.GoodEuler.prim_semistableRepair
#print axioms EffectiveBSD.GoodEuler.semistableRepair_of_valid
#print axioms EffectiveBSD.GoodEuler.semistableRepair_spec
#print axioms EffectiveBSD.GoodEuler.primePolynomial_ne_one_of_c₄
#print axioms EffectiveBSD.GoodEuler.LevelProfile.dvd_rawSize
#print axioms EffectiveBSD.GoodEuler.LevelProfile.dvd_c₄
#print axioms EffectiveBSD.GoodEuler.LevelProfile.dvd_pow_of_depth
#print axioms EffectiveBSD.GoodEuler.LevelProfile.dvd_pow_of_additive
#print axioms EffectiveBSD.GoodEuler.LevelProfile.dvd_of_nontrivial
#print axioms EffectiveBSD.GoodEuler.LevelProfile.dvd_of_rawSemistable
#print axioms EffectiveBSD.GoodEuler.profile_of_strongAt
#print axioms EffectiveBSD.GoodEuler.level_le_of_rawSemistable
#print axioms EffectiveBSD.GoodEuler.not_good_of_unit_c₄
#print axioms EffectiveBSD.GoodEuler.primePolynomial_linear
#print axioms EffectiveBSD.GoodEuler.prim_rawRadical
#print axioms EffectiveBSD.GoodEuler.exponent_one_of_rawSemistable
#print axioms EffectiveBSD.GoodEuler.level_eq_rawRadical
#print axioms EffectiveBSD.GoodEuler.eventually_L_ne
#print axioms EffectiveBSD.GoodEuler.CompletionData.unique
#print axioms EffectiveBSD.GoodEuler.HasLevel.unique
#print axioms EffectiveBSD.GoodEuler.strongAt_hasLevel
#print axioms EffectiveBSD.GoodEuler.level_le_of_small_completion
#print axioms EffectiveBSD.GoodEuler.hasLevel_iff_rawRadical
#print axioms EffectiveBSD.GoodEuler.completion_scale_of_rawSemistable
#print axioms EffectiveBSD.GoodEuler.prim_completion_level
#print axioms EffectiveBSD.GoodEuler.prim_signCode
#print axioms EffectiveBSD.GoodEuler.CompletionData.order_eq
#print axioms EffectiveBSD.GoodEuler.CompletionData.root_sign
#print axioms EffectiveBSD.GoodEuler.CompletionData.signCode_eq
#print axioms EffectiveBSD.GoodEuler.computable_invariantCodes
#print axioms EffectiveBSD.GoodEuler.invariantCodes_spec
#print axioms EffectiveBSD.GoodEuler.prim_rawSize
#print axioms EffectiveBSD.GoodEuler.rawSize_pos
#print axioms EffectiveBSD.GoodEuler.excluded_iff_dvd_rawSize
#print axioms EffectiveBSD.GoodEuler.prim_correctionCost
#print axioms EffectiveBSD.GoodEuler.correctionCost_eq
#print axioms EffectiveBSD.GoodEuler.localDenom_shape
#print axioms EffectiveBSD.GoodEuler.hasSum_dilate_dirichlet
#print axioms EffectiveBSD.GoodEuler.hasSum_dilate_exp
#print axioms EffectiveBSD.GoodEuler.BoundedExpansion.correction
#print axioms EffectiveBSD.GoodEuler.BoundedExpansion.bound
#print axioms EffectiveBSD.GoodEuler.incomplete_exp_bound
#print axioms EffectiveBSD.GoodEuler.prim_growthCost
#print axioms EffectiveBSD.GoodEuler.computable_growthCost
#print axioms EffectiveBSD.GoodEuler.incomplete_small
#print axioms EffectiveBSD.Mellin.mellin_eq_LSeries
#print axioms EffectiveBSD.Mellin.analyticOnNhd_mellin_series
#print axioms EffectiveBSD.Mellin.mellinConvergent_series
#print axioms EffectiveBSD.Mellin.integrableOn_moment
#print axioms EffectiveBSD.Mellin.iteratedDeriv_eq_moment
#print axioms EffectiveBSD.Mellin.eqOn_mellin_factor
#print axioms EffectiveBSD.Mellin.analyticOrderAt_mellin_eq
#print axioms EffectiveBSD.Mellin.analyticOrderAt_eq_iff_moments
#print axioms EffectiveBSD.Mellin.isLeast_moment
#print axioms EffectiveBSD.Mellin.analyticOrderAt_mellin_eq_of_product
#print axioms EffectiveBSD.Mellin.isLeast_moment_of_product
#print axioms EffectiveBSD.Mellin.analyticOrderAt_incomplete_mellin
#print axioms EffectiveBSD.Mellin.rank_isLeast_good_moment
#print axioms EffectiveBSD.Mellin.rank_isLeast_good_moment_of_quadratic
#print axioms EffectiveBSD.B3.riemann_error
#print axioms EffectiveBSD.B3.series_tail
#print axioms EffectiveBSD.B3.moment_eq_integral
#print axioms EffectiveBSD.B3.moment_tail
#print axioms EffectiveBSD.B3.approx_series_exp
#print axioms EffectiveBSD.B3.approx_moments
#print axioms EffectiveBSD.B3.nonzero_moments
#print axioms EffectiveBSD.B3.approx_signed
#print axioms EffectiveBSD.B3.approx_moments_on
#print axioms EffectiveBSD.B3.nonzero_moments_on
#print axioms EffectiveBSD.B3.approx_moments_of_envelope
#print axioms EffectiveBSD.B3.small_of_fricke
#print axioms EffectiveBSD.B3.order_test
#print axioms EffectiveBSD.B3.moment_order_test_on
#print axioms EffectiveBSD.Small.incomplete_estimate
#print axioms EffectiveBSD.Small.approx_incomplete_moments
#print axioms EffectiveBSD.Small.computable_rank_family
#print axioms EffectiveBSD.Small.computable_code_rank_of_bounded_modularity
#print axioms EffectiveBSD.computable_code_rank
#print axioms EffectiveBSD.rank_algorithm
#print axioms EffectiveBSD.Level.val_lower
#print axioms EffectiveBSD.Level.det_lower
#print axioms EffectiveBSD.Level.pos_lower
#print axioms EffectiveBSD.Level.lower_zero
#print axioms EffectiveBSD.Level.lower_add
#print axioms EffectiveBSD.Level.move_zero
#print axioms EffectiveBSD.Level.move_add
#print axioms EffectiveBSD.Level.move_congr
#print axioms EffectiveBSD.Level.move_inv
#print axioms EffectiveBSD.Level.upper_lower
#print axioms EffectiveBSD.Level.upper_move
#print axioms EffectiveBSD.Level.move_B
#print axioms EffectiveBSD.Level.move_V
#print axioms EffectiveBSD.Level.move_operator
#print axioms EffectiveBSD.Level.transport
#print axioms EffectiveBSD.Level.hasQ_firstPart
#print axioms EffectiveBSD.Level.hasQ_secondPart
#print axioms EffectiveBSD.Level.score_operator
#print axioms EffectiveBSD.Level.hasQ_move
#print axioms EffectiveBSD.Level.notes_rec
#print axioms EffectiveBSD.Level.notes_square
#print axioms EffectiveBSD.Level.square_dvd
#print axioms EffectiveBSD.Level.move_select
#print axioms EffectiveBSD.Level.move_first
#print axioms EffectiveBSD.Level.notes_mul
#print axioms EffectiveBSD.Level.notes_pow
#print axioms EffectiveBSD.Level.notes_period
#print axioms EffectiveBSD.Level.vanishing
#print axioms EffectiveBSD.Level.lower_W
#print axioms EffectiveBSD.Level.sum_move_zero
#print axioms EffectiveBSD.Level.sum_move_zero_of_fricke
#print axioms EffectiveBSD.Level.primitive_of_prime_power
#print axioms EffectiveBSD.Level.lower_primitive
#print axioms EffectiveBSD.Level.self_conjugate
#print axioms EffectiveBSD.Level.move_width
#print axioms EffectiveBSD.Level.low_twist
#print axioms EffectiveBSD.Level.cyclo_exists
#print axioms EffectiveBSD.Level.lower_conjugate
#print axioms EffectiveBSD.Level.square_fixes
#print axioms EffectiveBSD.Level.primitive_automorphism
#print axioms EffectiveBSD.Level.cyclotomic_obstruction
#print axioms EffectiveBSD.Level.prim_levelCap
#print axioms EffectiveBSD.Level.levelCap_pos
#print axioms EffectiveBSD.Level.extra_exponent
#print axioms EffectiveBSD.Level.divides_levelCap
#print axioms EffectiveBSD.Level.cube_obstruction
#print axioms EffectiveBSD.Level.factorization_le
#print axioms EffectiveBSD.Level.factorization_le_eleven
#print axioms EffectiveBSD.Level.qGalois
#print axioms EffectiveBSD.Level.exponent_bound
#print axioms EffectiveBSD.Level.level_dvd_eleven
#print axioms EffectiveBSD.Level.level_dvd
#print axioms EffectiveBSD.Level.level_le
#print axioms EffectiveBSD.Level.boundedModularity
#print axioms EffectiveBSD.Small.modularAtMost_of_semistable
#print axioms EffectiveBSD.Small.modularAtMost_of_rawSemistable
#print axioms EffectiveBSD.Small.computable_rank_semistable_family
#print axioms EffectiveBSD.Small.semistable_rank_algorithm
#print axioms EffectiveBSD.RationalPoints.Torsion.Direct.bezout_num
#print axioms EffectiveBSD.RationalPoints.Torsion.Direct.bezout_den
#print axioms EffectiveBSD.RationalPoints.Torsion.Direct.direct_height
#print axioms EffectiveBSD.RationalPoints.Torsion.Direct.H_cube
#print axioms EffectiveBSD.RationalPoints.Torsion.Direct.prim_limit
#print axioms EffectiveBSD.RationalPoints.Torsion.Direct.square_den
#print axioms EffectiveBSD.RationalPoints.Torsion.Direct.square_X
#print axioms EffectiveBSD.RationalPoints.prim_torsionBound
#print axioms EffectiveBSD.RationalPoints.torsion_bound
#print axioms EffectiveBSD.RationalPoints.prim_torsionCodes
#print axioms EffectiveBSD.RationalPoints.torsionCodes_sound
#print axioms EffectiveBSD.RationalPoints.torsionCodes_nodup
#print axioms EffectiveBSD.RationalPoints.mem_torsionCodes_iff
#print axioms EffectiveBSD.RationalPoints.prim_torsionCount
#print axioms EffectiveBSD.RationalPoints.torsionCount_eq
#print axioms EffectiveBSD.RationalPoints.prim_isTorsionCode
#print axioms EffectiveBSD.RationalPoints.isTorsionCode_iff
#print axioms EffectiveBSD.RationalPoints.prim_extraTorsion
#print axioms EffectiveBSD.RationalPoints.extraTorsion_iff
#print axioms EffectiveBSD.Angles.Triangle.strict
#print axioms EffectiveBSD.Angles.Triangle.area_sq
#print axioms EffectiveBSD.Angles.all_cosines
#print axioms EffectiveBSD.Angles.fujiwara_iff
#print axioms EffectiveBSD.Angles.fujiwara_squarefree
#print axioms EffectiveBSD.Angles.congruent_iff_point
#print axioms EffectiveBSD.Angles.congruent_iff_rank_or_extra
#print axioms EffectiveBSD.Angles.congruent_iff_central_or_extra
#print axioms EffectiveBSD.Angles.computable_fujiwara_of_rank
#print axioms EffectiveBSD.Angles.computable_sidesOfRank
#print axioms EffectiveBSD.Angles.sidesOfRank_spec
#print axioms EffectiveBSD.Angles.torsion_iff_twice_eq_zero
#print axioms EffectiveBSD.Angles.im_shin_rank
#print axioms EffectiveBSD.Angles.im_shin_central
#print axioms EffectiveBSD.Angles.computable_im_shin
#print axioms EffectiveBSD.Angles.equilateral_exception
#print axioms EffectiveBSD.Angles.Balanced.rank_iff
#print axioms EffectiveBSD.Angles.odd_squares_rank
#print axioms EffectiveBSD.angle_rank_spec
#print axioms EffectiveBSD.computable_angle
#print axioms EffectiveBSD.computable_fujiwara
#print axioms EffectiveBSD.rational_sides_algorithm
#print axioms EffectiveBSD.Level.deep_two
#print axioms EffectiveBSD.Level.deep_three
#print axioms EffectiveBSD.Level.deep_prime
#print axioms EffectiveBSD.Level.deep_large
#print axioms EffectiveBSD.Level.linear_dvd
#print axioms EffectiveBSD.Level.prim_linearCap
#print axioms EffectiveBSD.Level.level_dvd_linear
#print axioms EffectiveBSD.Level.boundedModularityLinear
#print axioms EffectiveBSD.Level.Dyadic.odd_iff
#print axioms EffectiveBSD.Level.Dyadic.odd_eight
#print axioms EffectiveBSD.Level.Dyadic.odd_one_add
#print axioms EffectiveBSD.Level.Dyadic.odd_add_even
#print axioms EffectiveBSD.Level.Dyadic.odd_inverse
#print axioms EffectiveBSD.Level.Dyadic.odd_form
#print axioms EffectiveBSD.Level.Dyadic.shift_step
#print axioms EffectiveBSD.Level.Dyadic.shift_q
#print axioms EffectiveBSD.Level.Dyadic.shift_u
#print axioms EffectiveBSD.Level.Dyadic.odd_square
#print axioms EffectiveBSD.Level.Dyadic.shift_v
#print axioms EffectiveBSD.Level.Dyadic.odd_nat_iff
#print axioms EffectiveBSD.Level.Dyadic.inverse_pair
#print axioms EffectiveBSD.Level.Dyadic.normal_pair
#print axioms EffectiveBSD.Level.Dyadic.e_injective
#print axioms EffectiveBSD.Level.Dyadic.e_ne
#print axioms EffectiveBSD.Level.Dyadic.e_pow
#print axioms EffectiveBSD.Level.Dyadic.primitive_e
#print axioms EffectiveBSD.Level.Dyadic.primitive_e₂
#print axioms EffectiveBSD.Level.Dyadic.e_of_primitive
#print axioms EffectiveBSD.Level.Dyadic.e_eight
#print axioms EffectiveBSD.Level.Dyadic.beta_ne
#print axioms EffectiveBSD.Level.Dyadic.pair_sum
#print axioms EffectiveBSD.Level.Dyadic.beta_times
#print axioms EffectiveBSD.Level.Dyadic.odd_orbit
#print axioms EffectiveBSD.Level.Dyadic.step_square
#print axioms EffectiveBSD.Level.Dyadic.slide_turn
#print axioms EffectiveBSD.Level.Dyadic.turn_add
#print axioms EffectiveBSD.Level.Dyadic.turn_add_form
#print axioms EffectiveBSD.Level.Dyadic.turn_smul
#print axioms EffectiveBSD.Level.Dyadic.hasQ_slide
#print axioms EffectiveBSD.Level.Dyadic.hasQ_turn
#print axioms EffectiveBSD.Level.Dyadic.hasQ_slide_turn
#print axioms EffectiveBSD.Level.Dyadic.B_nat
#print axioms EffectiveBSD.Level.Dyadic.B_double
#print axioms EffectiveBSD.Level.Dyadic.B_even
#print axioms EffectiveBSD.Level.Dyadic.even_coeff
#print axioms EffectiveBSD.Level.Dyadic.pitches_even
#print axioms EffectiveBSD.Level.Dyadic.pitches_odd
#print axioms EffectiveBSD.Level.Dyadic.turn_two
#print axioms EffectiveBSD.Level.Dyadic.odd_first
#print axioms EffectiveBSD.Level.Dyadic.turn_one
#print axioms EffectiveBSD.Level.Dyadic.normalized
#print axioms EffectiveBSD.Level.Dyadic.odd_impossible
#print axioms EffectiveBSD.Level.Dyadic.no_512
#print axioms EffectiveBSD.Level.two_le_eight
#print axioms EffectiveBSD.Level.prim_sharpCap
#print axioms EffectiveBSD.Level.level_dvd_sharp
#print axioms EffectiveBSD.Level.boundedModularitySharp
