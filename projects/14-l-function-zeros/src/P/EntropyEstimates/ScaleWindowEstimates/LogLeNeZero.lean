module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

private theorem oneLeLog_34 (c' : ℕ) {T Θ qInProof : ℝ} (hΘ : 100 ≤ Θ)
    (hpowImpl : Θ ^ (4000 * (c' + 1)) ≤ T) (hR : 1 ≤ qInProof) (differentiableOnEqExp : Real.log qInProof ≤ Θ ^ 2) :
    ∃ Q : ℕ, 1 ≤ Q ∧ qInProof * T ^ c' ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) / 2 := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have coefficientNormInProof : 1 ≤ T := le_trans (one_le_pow₀ hOneStrictBound_2) hpowImpl
  have hT0Impl : 0 < T := by linarith
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hT0Impl _
  have hSBound_11 : Θ ^ (2 * (c' + 1)) ≤ s := by
    have h1 : (Θ ^ (2 * (c' + 1))) ^ (2000 : ℕ) ≤ T := by
      rw [← pow_mul]; convert hpowImpl using 2; ring
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    rw [hs]; convert h2 using 2; norm_num
  have mulIdentity_8 : (4000 : ℝ) * (c' + 1) ≤ s := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 9999) (c' + 1)
    have hmarkedImpl : (10000 : ℝ) ^ (c' + 1) ≤ Θ ^ (2 * (c' + 1)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    norm_num at hb
    have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    nlinarith
  have hTBound_3 : Θ ^ 2 ≤ s := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hSBound_11
  have logInProof_155 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
  have hLogBound_37 : Real.log T = 2000 * Real.log s := by
    rw [hs, Real.log_rpow hT0Impl]; ring
  have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  set B := s * (1 + 2000 * c') with hB
  set X := max (qInProof * T ^ c') (Real.exp s) with hX
  have hX1 : 1 ≤ X := le_max_of_le_right (Real.one_le_exp hs0.le)
  have hXB : X ≤ Real.exp B := by
    refine max_le ?_ (Real.exp_le_exp.mpr (by nlinarith))
    have hR0Impl : 0 < qInProof := by linarith
    have e1 : qInProof * T ^ c' = Real.exp (Real.log qInProof + c' * Real.log T) := by
      rw [Real.exp_add, Real.exp_log hR0Impl, Real.exp_nat_mul, Real.exp_log hT0Impl]
    rw [e1, Real.exp_le_exp, hLogBound_37]
    nlinarith
  have hQLeX : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hQ2Impl : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X); linarith
  have hQPos : (0 : ℝ) < ⌈X⌉₊ := by linarith
  refine ⟨⌈X⌉₊, ?_, le_trans (le_max_left _ _) hQLeX, ?_, ?_⟩
  · exact_mod_cast (le_trans hX1 hQLeX)
  · rw [← Real.log_exp s]
    exact Real.log_le_log (Real.exp_pos s) (le_trans (le_max_right _ _) hQLeX)
  · have hs2Impl : T ^ (1 / 1000 : ℝ) = s ^ 2 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
    have hl : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log 2 + B := by
      calc Real.log (⌈X⌉₊ : ℝ) ≤ Real.log (2 * Real.exp B) :=
            Real.log_le_log hQPos (by linarith)
        _ = Real.log 2 + B := by rw [Real.log_mul (by norm_num) (Real.exp_pos B).ne', Real.log_exp]
    have hl2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hs2Impl]
    have hm := mul_le_mul_of_nonneg_left mulIdentity_8 hs0.le
    nlinarith

theorem logLeNeZero (hH : NeZeroMeasurableConditionCondition) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    (∀ (α : matrixInProof_2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AtTopMeasureCondition sc Q (icoIndicator_2 g i₀ kl hMap α))) →
    ∀ qInProof : ℝ, 1 ≤ qInProof → Real.log qInProof ≤ Θ ^ 2 →
    ∃ (Q : ℕ) (_ : NeZero Q), qInProof * sc.T ^ c' ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
      Nonempty (∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc Q (icoIndicator_2 g i₀ kl hMap α)) := by
  refine ⟨0, 4000 * (c' + 1), ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl hMap hS sinInProof_4 qInProof hR differentiableOnEqExp
  obtain ⟨Q, hQ1Impl, hQR, hPosOfNeZeroIdentity, hLogIdentity_16⟩ := oneLeLog_34 c' hS.leTransLe hS.hPowBound_7 hR differentiableOnEqExp
  have : NeZero Q := ⟨by omega⟩
  have hLtOfLtOfLeIdentity : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
  have hLogIdentity_115 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  exact ⟨Q, inferInstance, hQR, hLogIdentity_16, ⟨fun α => (sinInProof_4 α Q hPosOfNeZeroIdentity hLogIdentity_115).some⟩⟩

end ArtinLSeries.Filter
