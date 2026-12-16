module
public import P.ResidueBoxFamilies.CoefficientNets.ExistsSubmoduleNeZero
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.OneLeIffNeZeroNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem coeffConditionFam_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {κ m submoduleInProof_18 C : ℕ} [NeZero submoduleInProof_18] {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ}
    (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hC : 8 ≤ C) (hϖ : 0 < (ϖ : ℝ))
    (hR : (ϖ : ℝ) * Θ ^ C ≤ R) (hLogBound_76 : Real.log submoduleInProof_18 ≤ Θ) (hLogBound_37 : Real.log sc.T ≤ Θ) :
    (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (FamilyOperations.distDistBound (artinLSeries_26 m 0 v) id
        (famInProof (w := w) 0 v (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18)))) ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) 0 v (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18)))
        ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    ∃ R₀ : ℕ, FamilyOperations.CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18) 1) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  have hLeTransIdentity_9 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hTne : sc.T ≠ 0 := hT0Impl.ne'
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr hT0Impl
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hZeroLtIffIdentity : (0 : ℝ) < Θ := by linarith
  have hσ : (1 : ℝ) ≤ Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : ∀ X : MixedSampleSpace → CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18, IsUniformLocal X → ArithmeticProofFramework.ResidueGeometry.H X ≤ Θ ^ 2 := by
    intro X hX
    have hcard : Fintype.card (CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18) = submoduleInProof_18 ^ κ := by
      simp [CoeffEvalCondition, matrixInProof_2, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hN1 : (1 : ℝ) ≤ submoduleInProof_18 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne submoduleInProof_18)
    have hAlgebraMapNeZero : 0 ≤ Real.log submoduleInProof_18 := Real.log_nonneg hN1
    calc ArithmeticProofFramework.ResidueGeometry.H X ≤ Real.log (Fintype.card (CoeffEvalCondition ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18)) :=
          logBound_3 hX.1
      _ = κ * Real.log submoduleInProof_18 := by rw [hcard]; push_cast; rw [Real.log_pow]
      _ ≤ Θ * Θ := mul_le_mul hκ hLogBound_76 hAlgebraMapNeZero hFrameIdentity_4
      _ = Θ ^ 2 := by ring
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m + 4) := ⟨_, rfl⟩
  have hAddEqMulLeMulRight : (0 : ℝ) < 4 * m + 4 := by linarith
  have hδ : 0 < δ := by rw [hAddIdentity_8]; exact div_pos he0 hAddEqMulLeMulRight
  have hTBound_4 : δ ≤ (sc.T)⁻¹ := by
    rw [hAddIdentity_8]; exact div_le_self he0.le (by linarith)
  have hδ₁ : δ ≤ 1 := hTBound_4.trans (inv_le_one_of_one_le₀ (by linarith))
  have hMinEqMinLeLeft : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
    rw [hAddIdentity_8, mul_div_assoc', div_le_div_iff₀ hAddEqMulLeMulRight (by norm_num)]
    nlinarith
  have hL : Real.log (Θ / δ) = Real.log Θ + Real.log (4 * m + 4) + Real.log sc.T := by
    have : Θ / δ = Θ * (4 * m + 4) / (sc.T)⁻¹ := by rw [hAddIdentity_8]; field_simp
    rw [this, Real.log_div (mul_pos hZeroLtIffIdentity hAddEqMulLeMulRight).ne' he0.ne', Real.log_mul hZeroLtIffIdentity.ne' hAddEqMulLeMulRight.ne', Real.log_inv]
    ring
  have hLogEqLogLeLog_5 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos hZeroLtIffIdentity
  have hltInProof : Real.log (4 * m + 4) ≤ 4 * m + 4 - 1 := Real.log_le_sub_one_of_pos hAddEqMulLeMulRight
  have hA0Impl : 0 ≤ 1 + Real.log (Θ / δ) := by
    rw [hL]
    have := Real.log_nonneg hσ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * m + 4 by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ sc.T by linarith)
    linarith
  have hA : 1 + Real.log (Θ / δ) ≤ 7 * Θ := by rw [hL]; linarith
  have hr0 : 0 ≤ 20 * Θ * (1 + Real.log (Θ / δ)) := mul_nonneg (by linarith) hA0Impl
  have hrle : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ 140 * Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 20 * Θ)
    nlinarith
  have hTBound_8 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    have hpowImpl : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ hσ hC
    have := mul_le_mul_of_nonneg_right hpowImpl hϖ.le
    linarith
  have hPowEqBy_630 : 560 * Θ ^ 3 ≤ Θ ^ 8 := by
    have h5 : (560 : ℝ) ≤ Θ ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 5
      norm_num at this
      linarith
    calc 560 * Θ ^ 3 ≤ Θ ^ 5 * Θ ^ 3 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hFrameIdentity_4 3)
      _ = Θ ^ 8 := by ring
  have hr1 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ (R : ℝ) / ϖ := by nlinarith
  have hF : ∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) 0 v (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18)))
      ((padicIntDistinct v : ℝ) * ((0 : ℕ) * (20 * 1 * (1 + Real.log (1 / 1))))) ((padicIntDistinct v : ℝ) * ((0 : ℕ) * 1)) := fun v =>
    ArtinLSeries.BelowInProof.logLeCoeffCondition (w := w) (m := 0) v (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18) (padicIntDistinct v) le_rfl one_pos le_rfl
      (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
  refine ⟨fun v => ?_, fun v => ?_, ⟨R, ?_⟩⟩
  · intro X hX
    have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
    have hρ : ((artinLSeries_26 m 0 v : ℝ≥0) : ℝ) ≤ m := by cases v <;> simp [artinLSeries_26]
    obtain ⟨u₀, minimalPeriodInProof, hd₀⟩ := hF v X hX
    obtain ⟨y, hy, distInProof_13, -⟩ := isRatLePrimes w.bGt (Z := fun o => id (X o)) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨u₀ ⊞₂ (padicIntDistinct v) • ((artinLSeries_26 m 0 v) • y), ?_, ?_⟩
    · refine (minimalPeriodInProof.box ((hy.range.smul (artinLSeries_26 m 0 v)).smul (padicIntDistinct v))).mono ?_
      have k : ((padicIntDistinct v : ℝ≥0) : ℝ) * (((artinLSeries_26 m 0 v : ℝ≥0) : ℝ) * (20 * Θ * (1 + Real.log (Θ / δ)))) ≤
          4 * (Θ * (140 * Θ ^ 2)) :=
        mul_le_mul algebraMapInProof_149 (mul_le_mul (hρ.trans hm) hrle hr0 hFrameIdentity_4) (mul_nonneg (artinLSeries_26 m 0 v).2 hr0) (by norm_num)
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      nlinarith
    · show dist _ ((padicIntDistinct v) • ((famInProof (w := w) 0 v (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18)).Y X ⊞₂
          (artinLSeries_26 m 0 v) • entropyFiltration w.A.toGaussianGeometry fun o => id (X o))) ≤ _
      rw [RadialMetricAction.boxIdentity]
      refine (RadialMetricAction.distBound _ _ _ _).trans ?_
      have e1 : dist u₀ ((padicIntDistinct v) • (famInProof (w := w) 0 v (matrixInProof_47 ({0} : Finset (matrixInProof_2 κ 0 → ℤ)) submoduleInProof_18)).Y X) ≤ 0 := by
        have := hd₀
        simp only [Nat.cast_zero, zero_mul, mul_zero] at this
        exact this
      have e2 : dist ((padicIntDistinct v) • ((artinLSeries_26 m 0 v) • y)) ((padicIntDistinct v) • ((artinLSeries_26 m 0 v) • entropyFiltration w.A.toGaussianGeometry fun o => id (X o))) ≤
          ((padicIntDistinct v : ℝ≥0) : ℝ) * (((artinLSeries_26 m 0 v : ℝ≥0) : ℝ) * δ) := by
        rw [RadialMetricAction.distIdentity, RadialMetricAction.distIdentity]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left distInProof_13 (artinLSeries_26 m 0 v).2) (padicIntDistinct v).2
      have k : ((padicIntDistinct v : ℝ≥0) : ℝ) * (((artinLSeries_26 m 0 v : ℝ≥0) : ℝ) * δ) ≤ 4 * (m * δ) :=
        mul_le_mul algebraMapInProof_149 (mul_le_mul_of_nonneg_right hρ hδ.le) (mul_nonneg (artinLSeries_26 m 0 v).2 hδ.le) (by norm_num)
      linarith
  · intro X hX
    obtain ⟨u, hu, hd⟩ := hF v X hX
    refine ⟨u, hu.mono ?_, hd.trans ?_⟩
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact he0.le
  · intro X hX
    obtain ⟨y, hy, distInProof_13, -⟩ := isRatLePrimes w.bGt (Z := X) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨(1 : ℝ≥0) • y, (hy.range.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul]; exact hr1
    · show dist _ ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X) ≤ _
      rw [RadialMetricAction.distIdentity, NNReal.coe_one, one_mul]
      exact distInProof_13.trans hTBound_4

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.OneLeIffNeZeroNeZeroTheory
