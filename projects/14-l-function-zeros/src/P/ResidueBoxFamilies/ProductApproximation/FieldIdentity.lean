module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.ResidueBoxFamilies.ProductApproximation.ExpToNat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.LogLeLogIffPowLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem xLePow_20 {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  classical
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : ¬ X ≤ (2 : ℝ) ^ j := Nat.find_min hex (by omega)
    push_neg at hlt
    rw [pow_succ]
    linarith

theorem fieldIdentity : ∀ c' : ℕ, ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → MatrixInProof} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50), 1 ≤ x → MetricSpaceCountablePolynomialDep ce c c' B x carrierInProof_13 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, ArtinLSeries.Frame c' sc (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (FilterExpCondition.logInProof_3 η)) Θ z N (ofApply h η P) (fun α => 2 ^ e α) Ω := by
  intro c'
  refine ⟨0, fun ce _ => ⟨c', ?_⟩⟩
  intro B x carrierInProof_13 Θ sc h η M z σ _ P m N e hh hη existsCongr hx hs hm hP hcard he hN hN'
  have hPowEqPowLtOne : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
      have h1 := sc.ω.expLeAdd
      rw [hNeInProof, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P₀ hP₀
    exact h7.trans (sc.existsComputableEffectiveCase P₀ hP₀).2
  have hY0Impl : 0 < sc.Y := by linarith
  have hLogBound_41 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le hY0Impl]
    have := Real.exp_one_lt_d9
    linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hs.isDedekindDomainNeIsIntegral.hPowLeH
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogLeS_3 : 0 ≤ Real.log h := Real.log_nonneg hh1Impl
  have hhT : Real.log (h * sc.T) = Real.log h + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have hch : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := hs.hLogBound_8
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have logInProof_151 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  obtain ⟨k, hk1Impl, hk2Impl⟩ := xLePow_20 (one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ c')
  have hpowImpl : ∀ α, sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e α := by
    intro α
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [(he α).1]
  have htwo : 2 * sc.T ^ c' ≤ sc.Y ^ (3 * sc.n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have hSubmoduleIdentity_18 : ∀ α, k ≤ e α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((hk2Impl.trans htwo).trans (hpowImpl α))
  have hsplit : ∀ α, ((2 ^ e α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (e α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (hSubmoduleIdentity_18 α)]
  have hβ : (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (FilterExpCondition.logInProof_3 η)).β = h := by
    simp [ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat]
  refine ⟨fun α => 2 ^ (e α - k), hcard, hN, hN', fun α => (ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.measurableConditionOfApply_2 (P α) (hP α) hh hη existsCongr).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · beta_reduce
    rw [hβ]
    have hq : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ sc.Y ^ (3 * sc.n) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    push_cast
    exact hq.trans (hpowImpl α)
  · beta_reduce
    push_cast
    rw [Real.log_pow]
    exact (he α).2
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hk1Impl (by positivity)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hk2Impl (by positivity)

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.LogLeLogIffPowLeTheory
