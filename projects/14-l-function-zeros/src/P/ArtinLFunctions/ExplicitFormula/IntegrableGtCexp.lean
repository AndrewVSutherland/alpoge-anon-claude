module

public import P.ArtinLFunctions.ExplicitFormula.CexpLeAdd
public import P.ArtinLFunctions.ExplicitFormula.DifferentiableCexp
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace ArtinLSeries.DistLeIntegrableOneAddNormTheory

open Complex MeasureTheory ArtinLSeries.EVariationOnBoundedVariationOnTheory

theorem integrableGtCexp_2 {G : Type*} [Group G] [Fintype G] {T : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : ContDiffHasCompactSupportCondition T F) (σ : G) (c : ℝ) :
    Integrable fun t : ℝ => cexpInProof_7 T F σ (c + t * I) := by
  have hbound : ∀ τ, ∃ M, ∀ u ∈ Set.Icc 0 T, |F τ u| ≤ M := fun τ => by
    obtain ⟨_, hbv, _⟩ := hF τ
    refine ⟨|F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
    have h := hbv.dist_le hu ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at h
    have h' := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have htermImpl : ∀ τ, Integrable fun t : ℝ =>
      cexpInProof_6 T (F (σ * τ)) (c + t * I) * cexpInProof_6 T (F τ) (-(c + t * I)) := by
    intro τ
    obtain ⟨hm1, hHbound_9, _⟩ := hF (σ * τ)
    obtain ⟨hm2Impl, hHbound_8, _⟩ := hF τ
    obtain ⟨M1Impl, hM1⟩ := hbound (σ * τ)
    obtain ⟨M2, hM2⟩ := hbound τ
    have hd1Impl := (differentiableCexp hT.le hm1 hM1).continuous
    have hd2Impl := (differentiableCexp hT.le hm2Impl hM2).continuous
    obtain ⟨C1, hcomapImpl⟩ := cexpLeAdd hT hm1 hHbound_9 c c
    obtain ⟨C2Impl, submoduleMatrix_8⟩ := cexpLeAdd hT hm2Impl hHbound_8 (-c) (-c)
    have hcont : Continuous fun t : ℝ =>
        cexpInProof_6 T (F (σ * τ)) (c + t * I) * cexpInProof_6 T (F τ) (-(c + t * I)) := by
      fun_prop
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
      (by norm_num [Module.finrank_self])).const_mul (C1 * C2Impl)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h1 := hcomapImpl c t le_rfl le_rfl
    have h2 := submoduleMatrix_8 (-c) (-t) le_rfl le_rfl
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [abs_neg] at h2
    rw [norm_mul, Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, hneg]
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖cexpInProof_6 T (F (σ * τ)) (c + t * I)‖ * ‖cexpInProof_6 T (F τ) (↑(-c) + ↑(-t) * I)‖
        ≤ C1 / (1 + |t|) * (C2Impl / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C1 * C2Impl * ((1 + |t|) ^ 2)⁻¹ := by field_simp
  simp only [cexpInProof_7]
  exact integrable_finset_sum _ fun τ _ => htermImpl τ

end ArtinLSeries.DistLeIntegrableOneAddNormTheory
