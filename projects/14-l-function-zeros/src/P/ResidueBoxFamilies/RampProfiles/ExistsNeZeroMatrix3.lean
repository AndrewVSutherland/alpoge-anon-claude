module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses2
public import P.ResidueBoxFamilies.RampProfiles.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMatrix2
public import P.ResidueBoxFamilies.RampProfiles.SubmoduleBound
public import P.ResidueBoxFamilies.RampProfiles.FamLeCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem logInProof_127 {r : ℕ} {η : ℝ} (hη : 0 < η) (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (matrixInProof_197 r g l).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) := by
  refine ⟨fun k i j hij => ?_, fun j k => oneBound_150 r g l j k, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · show matrixInProof_197 r g l j k ≤ matrixInProof_197 r g l i k
    unfold matrixInProof_197
    by_cases h1 : j < g k
    · have h2 : i < g k := lt_of_le_of_lt hij h1
      rw [if_pos h1, if_pos h2]
      apply Real.toNNReal_le_toNNReal
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hmxImpl : max 0 ((l : ℝ) + i + 1 - g k) ≤ max 0 ((l : ℝ) + j + 1 - g k) :=
        max_le_max le_rfl (by linarith)
      linarith
    · rw [if_neg h1]
      exact zero_le
  · show matrixInProof_197 r g l j k = 0
    unfold matrixInProof_197
    split_ifs
    · rw [Real.toNNReal_eq_zero]
      have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hmxImpl := le_max_left 0 ((l : ℝ) + j + 1 - g k)
      exact div_nonpos_iff.2 (Or.inr ⟨by linarith, Nat.cast_nonneg r⟩)
    · rfl
  · have hOrderEqBy : j < g k := by
      by_contra hOrderEqBy
      apply hNeInProof
      unfold matrixInProof_197
      rw [if_neg hOrderEqBy]
    have hgk : g k ≠ 0 := by omega
    obtain ⟨hlo, hhi⟩ := hg k hgk
    have hk0Impl : 0 ≤ k := by
      by_contra hk
      push_neg at hk
      have hMulEqMulNegOfNegOfPos : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hk) hη
      have := Real.exp_lt_exp.2 hMulEqMulNegOfNegOfPos
      rw [Real.exp_zero] at this
      linarith
    refine ⟨hk0Impl, ?_⟩
    have differentiableOnEqExp : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      have := Real.log_le_log (Real.exp_pos _) hhi
      rwa [Real.log_exp] at this
    have hLogEqLogLtLog : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have existsDenCast : (k : ℝ) < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    unfold FilterExpCondition.logInProof_3
    exact Int.cast_lt.mp (lt_of_lt_of_le existsDenCast (Int.le_ceil _))

theorem existsNeZeroMatrix_5 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => matrixInProof_111 (matrixInProof_103 r (g α.1) α.2) (1 / 2))
      (fun α => matrixInProof_139 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    submoduleInProof_46 (famBox_8 q₁ Y.y) ≤ C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
  obtain ⟨naturalInProof_34, hce⟩ := existsNeZeroMatrix_2 hH
  refine ⟨naturalInProof_34, 12, fun ce hLeOfMaxLeLeftIdentity => ?_⟩
  obtain ⟨c₀, hc⟩ := hce ce hLeOfMaxLeLeftIdentity
  refine ⟨c₀, fun c hc₀ => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
  obtain ⟨ζ, hζ, hN⟩ := hc c hc₀ Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.isDedekindDomainNeIsIntegral.hPowLeH
  have hOneBound_22 : η ≤ 1 / 50 := le_trans H.hLe_3 (by norm_num)
  have hrn : r ≤ sc.n := by exact_mod_cast H.r_le
  have hs0 : 0 ≤ Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : MixedSampleSpace → Box fun _ : σ₀ × Fin (r + 1) => q, IsUniformLocal X
  · obtain ⟨X, hX⟩ := hex
    rw [submoduleIdentity_5 _ X hX]
    have h1 := TsubSelfDifNegTheory.distBound_86 ((famBox_8 q₁ Y.y).Y X) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X)
    have h2 := hN X hX
    have h3 := CeilToNatSelfLeToNatTheory.famLeCard hT hh H.hValuePos_2 hOneBound_22 hrn
      (fun α => logInProof_127 H.hValuePos_2 (g α.1) (H.depth.2 α.1) α.2) ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hErrBound : ResidueFamilyEstimates.oneInProof sc 9 ≤ 1 := by
      unfold ResidueFamilyEstimates.oneInProof
      exact Real.rpow_le_one_of_one_le_of_nonpos hT (by rw [neg_nonpos]; positivity)
    have hcM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ ((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1)) := by
      have : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    have hOneLeSM := Real.sqrt_le_sqrt hcM
    have hSqrtEqSqrtNonneg_2 : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
    have h5 : (10 * e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) ≤
        11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
      have h6Impl : 10 * e + ResidueFamilyEstimates.oneInProof sc 9 ≤ 11 := by linarith [H.addLeLog]
      calc (10 * e + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
          ≤ 11 * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := mul_le_mul_of_nonneg_right h6Impl hSqrtEqSqrtNonneg_2
        _ ≤ 11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by linarith
    linarith
  · have h0 : submoduleInProof_46 (famBox_8 q₁ Y.y) = 0 := by
      unfold submoduleInProof_46
      rw [dif_neg hex]
    rw [h0]
    positivity

end ArtinLSeries.RampProfiles.PowLeNamesTheory_2
