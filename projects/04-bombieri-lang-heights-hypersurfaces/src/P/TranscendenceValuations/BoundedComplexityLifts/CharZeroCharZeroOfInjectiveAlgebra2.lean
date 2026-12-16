import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.Hom
import P.TranscendenceValuations.BoundedComplexityLifts.SubIsSymm
import P.TranscendenceValuations.BoundedComplexityLifts.EvalGt
import P.TranscendenceValuations.MordellLangCurves.FoundationsLemmas
set_option autoImplicit false
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
noncomputable section
namespace BoundedComplexity.K

theorem charZeroCharZeroOfInjectiveAlgebra_21 (ids : AlgebraicIndependentMatrixCondition) : ElimValuationSubringCondition := by
  intro K σ κ _ _ _ _ g hc a b hs hvImpl
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  obtain ⟨τ, _, y, c1, ind, sub, al⟩ := SummableSubMembershipCondition.valuationEqOne_4 (k := AlgebraicClosureCarrier) (Sum.elim a b)
  have c2 := hs.1
  have x : ∀ c {j}, EffectiveElimination.Le j (EffectiveElimination.T 0 (U c g)) (U c g) := fun c _ => .subInProof_2 (EffectiveElimination.xBound_2 0 _)
  have g0Impl := xBound_3 0 g
  have g1 : U 0 g + U 0 g ≤ U 1 g := mulLeAdd_6 0 1 (.add (x 0) (x 0))
  have g2 : U 1 g ≤ U 41 g := monotoneLe
  have continuousLinearMapInProof : g + 65536 ≤ U 41 g := addBound_56 40 g
  have subgroupInProof_2 := EffectiveElimination.xBound_2 20 (U 41 g)
  have sz : ∀ l, TotalDegreeCondition y (U 41 g) (Sum.elim a b l) := fun l => by
    have := (ids K (σ ⊕ κ) τ (U 1 g) (by omega) _ y ind).2.2 (hs.mono (xBound_3 1 g)) sub l (GrpLeadingCoeffNeZeroTheory.proveClosedDistanceConstraintsIff.2 (al l))
    rwa [addIdentity_141] at this
  have key : ∀ i, a i ≠ 0 → ∃ R : MvPolynomial κ ℤ, Bounded (EffectiveElimination.T 20 (EffectiveElimination.T 20 (U 41 g))) R ∧
      aeval (fun l => b l / a i) R = 0 ∧ R.coeff 0 ≠ 0 := fun i hi =>
    EffectiveElimination.B.evalGt K τ κ (EffectiveElimination.T 20 (U 41 g)) y (fun l => b l / a i) ⟨SummableSubMembershipCondition.algebraicIndependent_2 ind, by omega, fun l =>
      ((GrpLeadingCoeffNeZeroTheory.vanishingIdealIff K τ (σ ⊕ κ) (U 41 g) y _ ind (by omega) (by omega) sz).2.1 _ ⟨X (.inr l), X (.inl i), SummableSubMembershipCondition.mvPolynomialBound_3 (by omega) _,
        SummableSubMembershipCondition.mvPolynomialBound_3 (by omega) _, by rwa [aeval_X], by rw [aeval_X, aeval_X]; exact mul_div_cancel₀ _ hi⟩).2⟩
      fun O hO => SummableSubMembershipCondition.signIdentity O (hvImpl O (SummableSubMembershipCondition.elimBound_3 (AlgebraicClosure.isAlgebraic ℚ) O hO)) hi
  have decayLog : EffectiveElimination.T 20 (EffectiveElimination.T 20 (U 41 g)) ≤ U 43 g := leRflLeRfl (c := 42) (leRflLeRfl (c := 41) le_rfl)
  have liftExistsNatGe : 2 * (2 ^ U 43 g).factorial ≤ U 44 g := mulLeAdd_6 43 5 (.mul .ackBound (.primrecGtFactorial (.pow (j := 0) .ackBound (x 43))))
  have impLieMem : U 44 g ≤ U 90 g := monotoneLe
  have subDep_3 : U 44 g ≤ U 91 g := monotoneLe
  have inlInr_2 := Nat.factorial_pos (2 ^ U 43 g)
  refine ⟨(2 ^ U 43 g).factorial, inlInr_2, by omega, fun α β h => ?_⟩
  obtain ⟨hi, hf⟩ := SummableSubMembershipCondition.both (α := α) (β := β) (G := 2 ^ U 43 g) fun i e => by
    obtain ⟨p, q⟩ := SummableSubMembershipCondition.spec (k := AlgebraicClosureCarrier) (z := Sum.elim a b) (z' := Sum.elim α β) (fun P p => h p) (.inl i) .inr e
    obtain ⟨R, r1, r2, addBound⟩ := key i p
    exact ⟨R, r1.2.trans (Nat.pow_le_pow_right two_pos decayLog), q R r2, addBound⟩
  refine ⟨hi, fun q => hf q.1, fun ha => ?_⟩
  have m := eNNRealBound_6 (b := β) ha genOneNeZeroGt 0 0 _ inlInr_2 (fun v => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hi v⟩)
    fun O => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hf O.1⟩
  generalize (2 ^ U 43 g).factorial = N at m liftExistsNatGe
  have l1 := Real.log_natCast_nonneg N
  have l2Impl := Real.log_le_self (Nat.cast_nonneg N)
  have expLeNorm : (2 : ℝ) * N ≤ U 91 g := by exact_mod_cast liftExistsNatGe.trans subDep_3
  have logLeMul := affineHeightNonneg β
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at m
  linarith

end BoundedComplexity.K
