module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MulLeLog

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

theorem stepEqIoc_5 {𝔏 : Type} [CompleteRankLattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y : L2Filtration 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : StepLogCondition y δ R) :
    ∫ a, χ (y.step a) =
      δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ), χ (y.step ((i : ℝ) * δ)) := by
  obtain ⟨hY, hCoeffIdentity_34⟩ := ArithmeticProofFramework.StepLogCondition.stepEqTop_3 hδ my (le_refl ⌊R / δ⌋₊)
  have hfunImpl : (fun a => χ (y.step a)) =
      fun a => (fun i : ℤ => χ (y.step ((i : ℝ) * δ))) ⌈a / δ⌉ := by
    funext a
    exact congrArg χ (ArithmeticProofFramework.StepLogCondition.coneIdentity_11 my a)
  rw [hfunImpl]
  refine ArithmeticProofFramework.integralEqSum_2 hδ (fun i : ℤ => χ (y.step ((i : ℝ) * δ)))
    (Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have h1 : y.step ((i : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hCoeffIdentity_34]
      exact hY.anti hi
    simp only [h1, htop]
  · simp only [hY.bot i hi, hbot]

theorem stepEqIoc_4 {𝔏 : Type} [CompleteRankLattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y z : L2Filtration 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : StepLogCondition y δ R) (idealMvPolynomial : StepLogCondition z δ R) :
    ∫ c, χ ((y ⊞₂ z).step c) =
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ),
        χ (ArithmeticProofFramework.NumberFieldFinrankCondition_10.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
          (fun j : ℤ => z.step ((j : ℝ) * δ)) i) := by
  obtain ⟨hY, hCoeffIdentity_34⟩ := ArithmeticProofFramework.StepLogCondition.stepEqTop_3 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨hZImpl, hZtop⟩ := ArithmeticProofFramework.StepLogCondition.stepEqTop_3 hδ idealMvPolynomial (le_refl ⌊R / δ⌋₊)
  have hfunImpl : (fun c => χ ((y ⊞₂ z).step c)) =
      fun c => (fun i : ℤ => χ (ArithmeticProofFramework.NumberFieldFinrankCondition_10.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i)) ⌈c / δ⌉ := by
    funext c
    exact congrArg χ (ArithmeticProofFramework.StepLogCondition.stepEqConv hδ my idealMvPolynomial c)
  rw [hfunImpl]
  refine ArithmeticProofFramework.integralEqSum_2 hδ (fun i : ℤ => χ (ArithmeticProofFramework.NumberFieldFinrankCondition_10.conv ⌊R / δ⌋₊
    (fun j : ℤ => y.step ((j : ℝ) * δ)) (fun j : ℤ => z.step ((j : ℝ) * δ)) i))
    (Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have hz1Impl : z.step (((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hZtop]
      exact hZImpl.anti (by omega)
    have h1 : ArithmeticProofFramework.NumberFieldFinrankCondition_10.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i = ⊤ := by
      refine le_antisymm le_top ?_
      have hle := ArithmeticProofFramework.NumberFieldFinrankCondition_10.subLeConv hY hZImpl.anti i (-(⌊R / δ⌋₊ : ℤ))
      simp only [hCoeffIdentity_34, hz1Impl, top_inf_eq] at hle
      exact hle
    simp only [h1, htop]
  · simp only [ArithmeticProofFramework.NumberFieldFinrankCondition_10.convEqBot hZImpl hi, hbot]

theorem stepBoundInProof_34 {𝔏 : Type} [CompleteRankLattice 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : L2Filtration 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (algebraMapInProof_163 : δ ≤ R)
    (my : StepLogCondition y δ R) (idealMvPolynomial : StepLogCondition z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hx : (1 : ℝ) ≤ R / δ := (one_le_div hδ).mpr algebraMapInProof_163
  obtain ⟨q, hq, hqb⟩ := ArithmeticProofFramework.mulLeLog hx
  obtain ⟨hY, hCoeffIdentity_34⟩ := ArithmeticProofFramework.StepLogCondition.stepEqTop_3 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨hZImpl, hZtop⟩ := ArithmeticProofFramework.StepLogCondition.stepEqTop_3 hδ idealMvPolynomial (le_refl ⌊R / δ⌋₊)
  have hmainImpl := ArithmeticProofFramework.NumberFieldFinrankCondition_10.iocBound hY hZImpl hq (hCoeffIdentity_34.trans hZtop.symm) (fun a => a ∈ P)
    (fun j => ⟨hy _, hz _⟩) (fun a b ha hb => hsup a ha b hb) (fun a b ha hb => hinf a ha b hb) χ hbot e
    (fun a b ha hb => hχ a ha b hb)
  rw [Finset.sum_add_distrib] at hmainImpl
  beta_reduce at hmainImpl
  rw [stepEqIoc_5 χ hbot htop hδ my, stepEqIoc_5 χ hbot htop hδ idealMvPolynomial,
    stepEqIoc_4 χ hbot htop hδ my idealMvPolynomial]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have hLogNonneg_2 : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left hmainImpl hδ.le
  have h5 := mul_le_mul_of_nonneg_left hLogNonneg_2 he
  nlinarith [h4, h5]

end ZeroFreeHalfPlane.Field
