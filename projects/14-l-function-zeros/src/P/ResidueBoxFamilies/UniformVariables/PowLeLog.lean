module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.SubOneLtFloorCeilPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem powLePowRightUnfoldLe {sc : UltrafilterTendstoAtTopRepData} (hT : TendstoNhdsCondition sc) : 2 ≤ sc.T := by
  have h : (10 : ℝ) ≤ 10 ^ 5000 := by
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1 : (10 : ℝ) ^ 5000 ≤ sc.T := by unfold TendstoNhdsCondition at hT; exact hT.1
  exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (h.trans h1)

theorem aBound_18 {a b c : ℝ} (ha : 1 ≤ a) (hc : 2 ≤ c) (h : a * c ≤ b) : a ≤ ⌊b⌋₊ := by
  have h1 := Nat.sub_one_lt_floor b
  have h2 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ a)
  linarith

theorem factorialBound_5 {sc : UltrafilterTendstoAtTopRepData} (hT : TendstoNhdsCondition sc) :
    ∃ K : ℕ, 0 < K ∧ sc.T ^ 10 ≤ (K : ℝ) ∧ Real.log K ≤ 11 * Real.log sc.T := by
  have hT2Impl := powLePowRightUnfoldLe hT
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hExpBound_10 : 1 ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hpos : 0 < ⌈sc.T ^ 10⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨⌈sc.T ^ 10⌉₊, hpos, Nat.le_ceil _, ?_⟩
  have hK : (⌈sc.T ^ 10⌉₊ : ℝ) ≤ sc.T ^ 11 := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    have h2 : sc.T ^ 11 = sc.T ^ 10 * sc.T := by ring
    have h3 := mul_le_mul_of_nonneg_left hT2Impl (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    linarith
  have hK0 : (0 : ℝ) < ⌈sc.T ^ 10⌉₊ := by exact_mod_cast hpos
  calc Real.log ⌈sc.T ^ 10⌉₊ ≤ Real.log (sc.T ^ 11) := Real.log_le_log hK0 hK
    _ = 11 * Real.log sc.T := by rw [Real.log_pow]; push_cast; ring

theorem powLeLog_14 {sc : UltrafilterTendstoAtTopRepData} (hT : TendstoNhdsCondition sc) {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {lo U : ℝ} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (intermediateFieldInProof_8 : σ ⊕ σ → ℕ) [∀ s, NeZero (intermediateFieldInProof_8 s)]
    (elimInProof_170 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 10 ≤ intermediateFieldInProof_8 s)
    (hLoLeLog_3 : ∀ s, lo ≤ Real.log (intermediateFieldInProof_8 s) ∧ Real.log (intermediateFieldInProof_8 s) ≤ U - 10 * Real.log sc.T) :
    ∃ Q₀ Q' : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q' α) ∧ ∀ α,
      (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U ∧
      (q α : ℝ) * sc.T ^ 10 ≤ Q' α ∧ lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U ∧
      (Q' α : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧ (intermediateFieldInProof_8 (Sum.inl α) : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧
      (intermediateFieldInProof_8 (Sum.inr α) : ℝ) * sc.T ^ 4 ≤ Q' α := by
  have hT2Impl := powLePowRightUnfoldLe hT
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hpowImpl : ∀ k : ℕ, 1 ≤ k → 2 ≤ sc.T ^ k := fun k hk =>
    hT2Impl.trans ((pow_one sc.T).symm.le.trans (pow_le_pow_right₀ coefficientNormInProof hk))
  have hClosedBallMembership : 0 < Real.exp U := Real.exp_pos U
  have coefficientNormInProof_3 : 0 < sc.T ^ 5 := pow_pos hT0Impl 5
  have hY : Real.exp U / sc.T ^ 5 * sc.T ^ 5 = Real.exp U := div_mul_cancel₀ _ coefficientNormInProof_3.ne'
  have hY0Impl : 0 ≤ Real.exp U / sc.T ^ 5 := div_nonneg hClosedBallMembership.le coefficientNormInProof_3.le
  have hIntermediateFieldEqOneLeIffNeZero : ∀ s, (1 : ℝ) ≤ intermediateFieldInProof_8 s := fun s => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hq1Impl : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hIntermediateFieldIdentity_24 : ∀ s, (intermediateFieldInProof_8 s : ℝ) * sc.T ^ 10 ≤ Real.exp U := fun s => by
    have h0 : (0 : ℝ) < intermediateFieldInProof_8 s := by linarith [hIntermediateFieldEqOneLeIffNeZero s]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos hT0Impl 10)), Real.log_mul h0.ne' (pow_pos hT0Impl 10).ne',
      Real.log_pow]
    push_cast
    linarith [(hLoLeLog_3 s).2]
  have hqX : ∀ α, (q α : ℝ) * sc.T ^ 30 ≤ Real.exp U := fun α => by
    have h0 : (0 : ℝ) < q α := by linarith [hq1Impl α]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos hT0Impl 30)), Real.log_mul h0.ne' (pow_pos hT0Impl 30).ne',
      Real.log_pow]
    push_cast
    linarith [hLogLeU α]
  have hIntermediateFieldIdentity_38 : ∀ s, (intermediateFieldInProof_8 s : ℝ) * sc.T ^ 5 ≤ Real.exp U / sc.T ^ 5 := fun s => by
    refine le_of_mul_le_mul_right ?_ coefficientNormInProof_3
    rw [hY]
    calc (intermediateFieldInProof_8 s : ℝ) * sc.T ^ 5 * sc.T ^ 5 = intermediateFieldInProof_8 s * sc.T ^ 10 := by ring
      _ ≤ _ := hIntermediateFieldIdentity_24 s
  have hYDvdQ : ∀ α, (q α : ℝ) * sc.T ^ 25 ≤ Real.exp U / sc.T ^ 5 := fun α => by
    refine le_of_mul_le_mul_right ?_ coefficientNormInProof_3
    rw [hY]
    calc (q α : ℝ) * sc.T ^ 25 * sc.T ^ 5 = q α * sc.T ^ 30 := by ring
      _ ≤ _ := hqX α
  have hLogLePow_13 : ∀ α, (1 : ℝ) ≤ q α * sc.T ^ 10 := fun α => one_le_mul_of_one_le_of_one_le (hq1Impl α) (one_le_pow₀ coefficientNormInProof)
  have hIntermediateFieldEqOneLeMulOfOneLe : ∀ s, (1 : ℝ) ≤ intermediateFieldInProof_8 s * sc.T ^ 4 := fun s => one_le_mul_of_one_le_of_one_le (hIntermediateFieldEqOneLeIffNeZero s) (one_le_pow₀ coefficientNormInProof)
  have hA : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U⌋₊ := fun α =>
    aBound_18 (hLogLePow_13 α) (hpowImpl 20 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 20 = q α * sc.T ^ 30 := by ring
            _ ≤ _ := hqX α)
  have hD : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun α =>
    aBound_18 (hLogLePow_13 α) (hpowImpl 15 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 15 = q α * sc.T ^ 25 := by ring
            _ ≤ _ := hYDvdQ α)
  have hQLeX : ∀ s, (intermediateFieldInProof_8 s : ℝ) ≤ ⌊Real.exp U⌋₊ := fun s =>
    aBound_18 (hIntermediateFieldEqOneLeIffNeZero s) (hpowImpl 10 (by norm_num)) (hIntermediateFieldIdentity_24 s)
  have hMulIdentity_19 : ∀ s, (intermediateFieldInProof_8 s : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun s =>
    aBound_18 (hIntermediateFieldEqOneLeIffNeZero s) (hpowImpl 5 (by norm_num)) (hIntermediateFieldIdentity_38 s)
  refine ⟨fun _ => ⌊Real.exp U⌋₊, fun _ => ⌊Real.exp U / sc.T ^ 5⌋₊, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U⌋₊ by linarith [hA α, hLogLePow_13 α])
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U / sc.T ^ 5⌋₊ by linarith [hD α, hLogLePow_13 α])
  have hX1 : (0 : ℝ) < ⌊Real.exp U⌋₊ := by linarith [hA α, hLogLePow_13 α]
  have hHahnSeriesIdentity : (1 : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := by linarith [hD α, hLogLePow_13 α]
  have hCardEqBy_4 : Real.exp U / sc.T ^ 5 ≤ Real.exp U := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ 5) hY0Impl
    linarith
  have hLogEqLogLeLog : Real.log ⌊Real.exp U⌋₊ ≤ U :=
    (Real.log_le_log hX1 (Nat.floor_le hClosedBallMembership.le)).trans_eq (Real.log_exp U)
  have hLogBound_41 : Real.log ⌊Real.exp U / sc.T ^ 5⌋₊ ≤ U :=
    (Real.log_le_log (by linarith) ((Nat.floor_le hY0Impl).trans hCardEqBy_4)).trans_eq (Real.log_exp U)
  refine ⟨hA α, (hLoLeLog_3 _).1.trans (Real.log_le_log (by linarith [hIntermediateFieldEqOneLeIffNeZero (Sum.inl α)]) (hQLeX _)), hLogEqLogLeLog, hD α,
    (hLoLeLog_3 _).1.trans (Real.log_le_log (by linarith [hIntermediateFieldEqOneLeIffNeZero (Sum.inl α)]) (hMulIdentity_19 _)), hLogBound_41, ?_, ?_, ?_⟩
  · refine aBound_18 (one_le_mul_of_one_le_of_one_le hHahnSeriesIdentity (one_le_pow₀ coefficientNormInProof)) hT2Impl ?_
    calc (⌊Real.exp U / sc.T ^ 5⌋₊ : ℝ) * sc.T ^ 4 * sc.T = ⌊Real.exp U / sc.T ^ 5⌋₊ * sc.T ^ 5 := by ring
      _ ≤ Real.exp U / sc.T ^ 5 * sc.T ^ 5 := mul_le_mul_of_nonneg_right (Nat.floor_le hY0Impl) coefficientNormInProof_3.le
      _ = Real.exp U := hY
  · refine aBound_18 (hIntermediateFieldEqOneLeMulOfOneLe _) (hpowImpl 6 (by norm_num)) ?_
    calc (intermediateFieldInProof_8 (Sum.inl α) : ℝ) * sc.T ^ 4 * sc.T ^ 6 = intermediateFieldInProof_8 (Sum.inl α) * sc.T ^ 10 := by ring
      _ ≤ _ := hIntermediateFieldIdentity_24 _
  · refine aBound_18 (hIntermediateFieldEqOneLeMulOfOneLe _) hT2Impl ?_
    calc (intermediateFieldInProof_8 (Sum.inr α) : ℝ) * sc.T ^ 4 * sc.T = intermediateFieldInProof_8 (Sum.inr α) * sc.T ^ 5 := by ring
      _ ≤ _ := hIntermediateFieldIdentity_38 _

end ArtinLSeries.ResidueFamilyEstimates.SubOneLtFloorCeilPosTheory
