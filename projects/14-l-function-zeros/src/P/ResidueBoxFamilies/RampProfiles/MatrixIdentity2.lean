module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.RampProfiles.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.FamZMod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem matrixIdentity_262 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2))
      (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    distLeAdd (famBox_8 q₁ Y.y) subringInProof_5 (10 * neZeroSubring + 300) (10 * em) := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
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
  have hCastPosIdentity_4 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hLogNonneg : 0 ≤ Real.log q := Real.log_nonneg hq0Impl
  have hLeTransIdentity_10 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hCastPosIdentity_4.le (one_le_pow₀ coefficientNormInProof)) H.hPowLeQ
  have hLogIdentity_24 : Real.log q₁ ≤ Real.log q := Real.log_le_log hCastPosIdentity_4 hLeTransIdentity_10
  have hsum : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ subringInProof_5 := by
    rw [H.hSubringEqPow]
    calc (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.hCardBound hLogNonneg (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have hImageBound : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ subringInProof_5 :=
    le_trans (mul_le_mul_of_nonneg_left hLogIdentity_24 (Nat.cast_nonneg _)) hsum
  have rangeInProof_117 := famZMod_16 (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (θ := 1 / 10)
    (by rw [div_le_one (by norm_num)]; norm_num) Y.mod
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hImageBound)
  have hsmImpl := smulInProof 10 rangeInProof_117
  refine hXValueNonneg hsmImpl ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2
