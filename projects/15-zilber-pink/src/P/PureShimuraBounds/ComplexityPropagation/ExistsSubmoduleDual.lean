import P.MumfordTateHeights.SymplecticBlockEmbeddings.SubmoduleCompletionSubmodule
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition2
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearCardCondition

set_option autoImplicit false
namespace PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
open SiegelModularVarieties SiegelOptimalBounds

theorem ackBound_2 {x : ℕ} : ack 5 (x + 999) ≤ A 2 x ∨ x < 999 := (lt_or_ge x 999).symm.imp_left fun h => by
  have : x + 999 ≤ ack 6 x := le_trans (by nlinarith [Nat.pow_le_pow_right (show 0 < x by omega) (show 2 ≤ x by omega)]) (ValInvImpTheory.mulEqDiagonal x)
  exact ack_le_ack (by decide) this
theorem submoduleSubfield_2 {x : ℕ} (B : ContainsSpecialLinearImpl x) {k : ℕ} (h : k ≤ 400 := by decide) : E k x ≤ A 2 x :=
  ((ackBound_12 (lt_ack_right 5 x).le k).trans (ack_le_ack le_rfl (by omega))).trans (ackBound_2.resolve_right (not_lt.2 (le_trans (by decide) B)))
theorem existsSubmoduleDual (iffSchemeSetting : ∀ g M, 0 < M → ∀ T, T ∈ univFilter_2 g M ↔ SiegelModularVarieties.GaloisOrbitLemmas.CardSubalgebraCondition T) (good : SubMembershipValuationCondition) (evalMemMul : ValuationConditionSubringCondition_2) (eqn : ValuationConditionSubringCondition) (subIff_4 : SubringValuationConditionCondition) (keySubalgebra : ContainsSpecialLinearCondition_3)
    (colLeSpan : ContainsSpecialLinearLieCondition_2) (n1 : ContainsSpecialLinearCardCondition_16) (powBoundInProof_3 : ContainsSpecialLinearSubmodule_3) (addLePow : ContainsSpecialLinearCardCondition_14) : AnalyticAtFderivCondition := fun g R B h => by
  have hM : 0 < 3 * SiegelOptimalBounds.subMembership g := mul_pos three_pos (Nat.factorial_pos _)
  have m : 3 * SiegelOptimalBounds.subMembership g ≤ A 4 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.traceEqZero B ((ack_le_ack le_rfl (by omega)).trans
    (ackBound_2.resolve_right (not_lt.2 (le_trans (by decide) B)))))
  have d3 : 3 ∣ 3 * SiegelOptimalBounds.subMembership g := dvd_mul_right _ _
  have valuationLtOne := good g _ hM (dvd_mul_left _ _)
  generalize 3 * SiegelOptimalBounds.subMembership g = M at *
  have b0Impl : E 20 M ≤ A 6 R := ((stepIffWIdentityLe 20 m).trans (submoduleSubfield_2 (ValInvImpTheory.factorialBound B))).trans_eq ValInvImpTheory.addIdentity_4
  generalize E 20 M = b at valuationLtOne b0Impl
  have factorialBoundIdentity := valuationLtOne.factorialBound
  have u : ∀ {a k}, a ≤ E k b → k ≤ 400 → a ≤ A 9 R := fun p q =>
    ValInvImpTheory.up ((p.trans ((stepIffWIdentityLe _ b0Impl).trans (submoduleSubfield_2 (ValInvImpTheory.factorialBound B) q))).trans_eq ValInvImpTheory.addIdentity_4)
  obtain ⟨e1, e2⟩ := evalMemMul g M b valuationLtOne
  have lv : SiegelModularVarieties.GaloisOrbitLemmas.subringInProof g M := ⟨dvd_trans ⟨4, rfl⟩ valuationLtOne.dvd, ⟨_, valuationLtOne.maxIdentity, iffSchemeSetting g M hM⟩, valuationLtOne.overSpec, _, e1⟩
  have t := subIff_4 g M _ lv ⟨valuationLtOne.mono (rBound 30 b), e1, (eqn g M b valuationLtOne lv).mono (up le_rfl)⟩
  rw [addIdentity_3] at t
  have c := keySubalgebra g M _ (factorialBoundIdentity.E _) (cardLeMinpoly _ valuationLtOne.subalgebraBound_2) hM (cardLeMinpoly _ valuationLtOne.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) t
  rw [addIdentity_3] at c
  have io : Fintype.card (idealMvPowerSeries_2 g) ≤ E 1 b := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact integralBoundEqMin factorialBoundIdentity (.add (.subInProof_2 valuationLtOne.subalgebraBound_2) (.subInProof_2 valuationLtOne.subalgebraBound_2))
  have residueEqZero : (0 : ℝ) < 1 / SiegelModularVarieties.N.polynomialIdentity g := one_div_pos.2 (by exact_mod_cast SiegelModularVarieties.N.polynomialIdentityPos g)
  obtain ⟨c₁, p1, s4Impl⟩ := powBoundInProof_3 g _ residueEqZero b factorialBoundIdentity valuationLtOne.subalgebraBound_2 (by rw [one_div, inv_inv]; exact_mod_cast valuationLtOne.red.2.2)
  obtain ⟨c₂, p2, s1⟩ := n1 (idealMvPowerSeries_2 g) c₁ s4Impl.1 _ (factorialBoundIdentity.E 2) (up io) p1
  rw [addIdentity_3] at p2
  have c3Impl := lt_min s4Impl.1 s1.1
  obtain ⟨C, p3Impl, cardGt⟩ := addLePow (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) _ (pow_pos c3Impl 2) _ (factorialBoundIdentity.E 4) (by
    rw [Fintype.card_prod]; exact polynomialIdentity_2 factorialBoundIdentity (.mul (.subInProof_2 (up io)) (.subInProof_2 (up io)))) (by
    rw [← inv_pow]
    refine xLeAdd factorialBoundIdentity (.pow (.subInProof_2 (inv_pos.2 c3Impl).le ?_) .ackBound)
    rcases min_choice c₁ c₂ with e | e <;> rw [e]
    exacts [castLeRBound p1, p2])
  rw [addIdentity_3] at p3Impl
  exact ⟨u io (by decide), ⟨M, ValInvImpTheory.up m, hM, (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3) (n := 4) (by decide) d3
    (dvd_trans ⟨16, rfl⟩ valuationLtOne.dvd) :), ⟨_, _, valuationLtOne.base⟩, valuationLtOne.overSpec, _, u le_rfl (by decide), _, u le_rfl (by decide), c⟩,
    (colLeSpan g b factorialBoundIdentity valuationLtOne.subalgebraBound_2).imp fun _ p => ⟨u p.1 (by decide), p.2⟩, _, c₁, c₂, C,
    ⟨residueEqZero, fun τ m => (valuationLtOne.red.1 τ m).imp fun _ => valuationLtOne.red.2.1 _⟩, s4Impl, s1, cardGt, p3Impl.trans (Nat.cast_le.2 (u le_rfl (by decide)))⟩
end PureShimuraBounds.AbsEqNatAbsIterateSuccApplyTheory
