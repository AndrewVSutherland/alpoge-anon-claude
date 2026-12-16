module
public import P.ResidueBoxFamilies.CoefficientNets.ExistsSubmoduleNeZero
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.OneLeIffNeZeroNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem coeffConditionFam_5 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {κ m N C : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hm1 : 1 ≤ m)
    (hC : 8 ≤ C) (realInProof_72 : (C : ℝ) ≤ Θ) (hϖ : 0 < (ϖ : ℝ)) (hR : (ϖ : ℝ) * Θ ^ C ≤ R)
    (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    (hbdImpl : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) (hLogBound_38 : Real.log N ≤ Θ)
    (hLogBound_37 : Real.log sc.T ≤ Θ) (v : SpecAlgebraicClosureCarrier) :
    FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  have hAStrictBound : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hLeTransIdentity_9 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLogBound_55 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos hFrameIdentity_4
  have hLogEqLogNonneg_64 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = (N : ℝ) * Θ ^ m * Θ ^ (2 * C) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Θ ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ (by linarith)
    rw [hAEqAdd]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have hR' : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ A + 1 := by
    intro x α
    refine (hbdImpl x α).trans ?_
    have hCm : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) realInProof_72 m
    have realInProof_62 : (κ : ℝ) * m ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul hκ hm (Nat.cast_nonneg _) (by linarith)
    have hPowEqOneLePow_25 : ((κ : ℝ) * m) ^ C ≤ Θ ^ (2 * C) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) realInProof_62 C
    have : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ A := by
      rw [hAEqAdd]; gcongr
    linarith
  have h1 : (1 : ℝ) ≤ A + 1 := by linarith
  have hLogIdentity_5 : Real.log (3 * (A + 1)) ≤ 4 * Θ ^ 2 := by
    have e1 : 3 * (A + 1) ≤ 6 * A := by linarith
    have e2 : Real.log (3 * (A + 1)) ≤ Real.log (6 * A) := Real.log_le_log (by positivity) e1
    have e3Impl : Real.log (6 * A) = Real.log 6 + Real.log N + m * Real.log Θ + (2 * C : ℕ) * Real.log Θ := by
      rw [hAEqAdd, show (6 : ℝ) * (N * Θ ^ m * Θ ^ (2 * C)) = 6 * N * Θ ^ m * Θ ^ (2 * C) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have e4 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have e5 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm (by linarith) hLogEqLogNonneg_64 (by linarith)
    have e6 : ((2 * C : ℕ) : ℝ) * Real.log Θ ≤ (2 * Θ) * Θ := by
      push_cast; exact mul_le_mul (by linarith) (by linarith) hLogEqLogNonneg_64 (by linarith)
    have e7Impl : Θ + 5 ≤ Θ ^ 2 := by nlinarith only [hΘ]
    linarith
  obtain ⟨σ, hRoots_5⟩ : ∃ σ : ℝ, σ = 3 * Θ ^ 2 := ⟨_, rfl⟩
  have hσ : 1 ≤ σ := by rw [hRoots_5]; nlinarith only [hΘ]
  have hPowIdentity_13 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ σ ^ 2 := by
    have hAlgebraMapNeZero : 0 ≤ Real.log (3 * (A + 1)) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ Θ * (2 * Θ) * (4 * Θ ^ 2) :=
      mul_le_mul e1 hLogIdentity_5 hAlgebraMapNeZero (by positivity)
    have e3Impl : Θ * (2 * Θ) * (4 * Θ ^ 2) ≤ σ ^ 2 := by rw [hRoots_5]; nlinarith only [pow_pos hFrameIdentity_4 4]
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr hT0Impl
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hAddIdentity_8]; positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hAddIdentity_8, div_le_one (by positivity)]; linarith
  have h := ArtinLSeries.BelowInProof.coeffConditionFam_2 (w := w) hinj h1 hR' v (padicIntDistinct v) hσ hPowIdentity_13 hδ hδ₁
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
  have hMemIcc : (0 : ℝ) ≤ ((padicIntDistinct v : ℝ≥0) : ℝ) := (padicIntDistinct v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [hAddIdentity_8]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have hLogEqLogNonneg_14 : Real.log σ ≤ 2 + 2 * Θ := by
    rw [hRoots_5, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast; linarith
  have hltInProof : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogEqLogNonneg_22 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hLogEqLogNonneg_38 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hValueNonneg_49 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA' : 1 + Real.log (σ / δ) ≤ 8 * Θ := by rw [hL]; linarith
  have hrange : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have k1Impl : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (8 * Θ) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    have k2Impl : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (8 * Θ)) :=
      mul_le_mul hm k1Impl (by rw [hL]; positivity) (by positivity)
    have k3 : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (8 * Θ))) :=
      mul_le_mul algebraMapInProof_149 k2Impl (by rw [hL]; positivity) (by norm_num)
    have k4 : 4 * (Θ * (20 * σ * (8 * Θ))) = 1920 * Θ ^ 4 := by rw [hRoots_5]; ring
    have k5 : 1920 * Θ ^ 4 ≤ Θ ^ 8 := by
      have : (1920 : ℝ) ≤ Θ ^ 4 := (by norm_num : (1920 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hΘ 4)
      have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
      calc 1920 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right this h4
        _ = Θ ^ 8 := by ring
    have k6 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have hpowImpl : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right hpowImpl hϖ.le
      linarith
    linarith
  have hErrBound : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [hAddIdentity_8]; field_simp
    rw [this]
    calc ((padicIntDistinct v : ℝ≥0) : ℝ) * ((sc.T)⁻¹ / 4) ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul_of_nonneg_right algebraMapInProof_149 (by positivity)
      _ = (sc.T)⁻¹ := by ring
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, StepCondition.mono hu hrange, hd.trans hErrBound⟩

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.OneLeIffNeZeroNeZeroTheory
