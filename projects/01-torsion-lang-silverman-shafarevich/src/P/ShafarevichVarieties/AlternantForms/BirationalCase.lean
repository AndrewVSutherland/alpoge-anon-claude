import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.SmallHeightTwists.Fin

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties

theorem birationalCase : ∀ a b, SzpiroImpl a b → NumberFieldHeightOneSpectrum_2 a b := by
  intro a b h N n d K _ _ S
  obtain ⟨c, h⟩ := h N n d (Module.finrank ℚ K)
  have hf : {f : MvPolynomial (Fin N) K | f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
      c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(NumberField.discr K : ℝ)|)}.Finite :=
    SmoothHypersurfaces.SepSmulRightInjectiveTheory.fin (SmoothHypersurfaces.SepSmulRightInjectiveTheory.inlEqMvPolynomial _)
  refine ⟨(hf.finite_subsets.image fun G => inrBound (Ideal.span G)).toFinset, fun I hI hl hg => ?_⟩
  obtain ⟨g, G, h1, h2⟩ := h K rfl S I hI hl hg
  refine ⟨g, (Set.Finite.mem_toFinset _).2 ⟨G, h2, ?_⟩⟩
  ext f
  exact (h1 f).symm

end ProjectiveVarieties
