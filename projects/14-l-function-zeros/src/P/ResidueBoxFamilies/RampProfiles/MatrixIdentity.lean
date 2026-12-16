module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses
public import P.ResidueBoxFamilies.RampProfiles.FamZMod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem matrixIdentity_262 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → MatrixInProof)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    distLeAdd (ResidueFamilyEstimates.famZMod_4 (1 / 2) (fun _ : σ => q₂) Y.y) subringInProof_5 (neZeroSubring + 20) em := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hpowImpl : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hc) H.step.pow_le
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hpowImpl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) hpowImpl
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hpowImpl
  have hq0Impl : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hCastPosIdentity_6 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have hLogNonneg : 0 ≤ Real.log q := Real.log_nonneg hq0Impl
  have hLeTransIdentity_60 : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hCastPosIdentity_6.le (one_le_pow₀ coefficientNormInProof)) H.hPowLeQ_2
  have hLogLePow_20 : Real.log q₂ ≤ Real.log q := Real.log_le_log hCastPosIdentity_6 hLeTransIdentity_60
  have hsum : (Fintype.card σ : ℝ) * Real.log q ≤ subringInProof_5 := by
    rw [H.hSubringEqPow]
    calc (Fintype.card σ : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.hCardBound hLogNonneg (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have hMaxCard : (Fintype.card σ : ℝ) * Real.log q₂ ≤ subringInProof_5 :=
    le_trans (mul_le_mul_of_nonneg_left hLogLePow_20 (Nat.cast_nonneg _)) hsum
  refine ResidueFamilyEstimates.famZMod_14 (q' := fun _ : σ => q₂) (by norm_num) Y.mod ?_ ?_
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hMaxCard

end ArtinLSeries.RampProfiles.PowLeNamesTheory
