module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.HrangeHRTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem existsNeZeroMatrix_13 : ∃ C₀ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ) (C : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap → C₀ ≤ C →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → ∀ v : SpecAlgebraicClosureCarrier,
      FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨8, 1, ?_⟩
  intro c hc w sc g _ ε Θ r κ m N _ ϖ i₀ kl hMap C hLogLeZ hC 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 R hR1 v
  have hΘ : (100 : ℝ) ≤ Θ := hLogLeZ.leTransLe
  have hm1 : 1 ≤ m := hLogLeZ.hOneLeM
  have hAStrictBound : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMBound_6 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hLogLeZ.hMLeR) hLogLeZ.r_le
  have hLe_51 : (κ : ℝ) ≤ Θ := hLogLeZ.realInProof_6
  have hLeTransIdentity_9 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [hLogLeZ.hExpIdentity]
    have := g.hValuePos
    positivity
  have hMaxEqLeMaxRight_3 : (8 : ℝ) ≤ C := by exact_mod_cast hC
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have hε0 : 0 < ε := hLogLeZ.ε_pos
    have hSubMemPow : ε ≤ 1 / 10 := hLogLeZ.cardDepLe
    have h8Impl : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h8Impl
    have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have hN := hLogLeZ.posCardLe
    have hadmImpl : sc.T ≤ (N : ℝ) := by
      have : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) hp
      linarith
    exact (Real.log_le_log hT0Impl hadmImpl).trans hLogLeZ.hLogBound_19
  set maxInProof_122 : ℝ := max qInProof 1 with hMatrixEqLeTrans_5
  have h1 : 1 ≤ maxInProof_122 := le_max_right _ _
  have hR' : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ maxInProof_122 := fun x α => (matrixInProof_955 x α).trans (le_max_left _ _)
  set σ : ℝ := 2 * Θ ^ 2 with hRoots_5
  have hσ : 1 ≤ σ := by nlinarith
  have hPowIdentity_13 : (κ : ℝ) * (m + 1) * Real.log (3 * maxInProof_122) ≤ σ ^ 2 := by
    have hFinrankIdentity_3 : Real.log maxInProof_122 ≤ Θ ^ 2 := by
      rcases le_total qInProof 1 with h | h
      · rw [hMatrixEqLeTrans_5, max_eq_right h, Real.log_one]; positivity
      · rw [hMatrixEqLeTrans_5, max_eq_left h]; exact hLogLePow_15
    have realInProof_36 : Real.log (3 * maxInProof_122) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log (3 * maxInProof_122) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hLe_51 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * maxInProof_122) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 realInProof_36 hAlgebraMapNeZero (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have e3Impl : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have e4 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [hRoots_5]; ring
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr hT0Impl
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set δ : ℝ := (sc.T)⁻¹ / (4 * m) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hAddIdentity_8, div_le_one (by positivity)]; nlinarith
  have h := ArtinLSeries.BelowInProof.coeffConditionFam_2 (w := w) hinj h1 hR' v (padicIntDistinct v) hσ hPowIdentity_13 hδ hδ₁
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
  have hMemIcc : (0 : ℝ) ≤ ((padicIntDistinct v : ℝ≥0) : ℝ) := (padicIntDistinct v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [hAddIdentity_8]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have hLogEqLogNonneg_14 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hltInProof : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogEqLogNonneg_22 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hLogEqLogNonneg_38 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hValueNonneg_49 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [hRoots_5] at hLogEqLogNonneg_14; nlinarith
  have hrange : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have k1Impl : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hA0Impl : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
    have k2Impl : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul hMBound_6 k1Impl (by positivity) (by positivity)
    have k3 : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul algebraMapInProof_149 k2Impl (by positivity) (by norm_num)
    have k4 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [hRoots_5]; ring
    have k5 : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have k6 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have hpowImpl : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right hpowImpl hϖ.le
      linarith
    linarith
  have hErrBound : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [hAddIdentity_8]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, StepCondition.mono hu hrange, hd.trans hErrBound⟩

end ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.HrangeHRTheory
