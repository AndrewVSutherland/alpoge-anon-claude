import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.IsHomogeneousCValuationLeIff

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties

theorem integralAlgebraicClosureMap : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → InrBoundGenCondition := by
  intro o _ N n d E R J _ _ _ _ _ G l S x D _ hp a b hm α hα
  obtain ⟨P, hP, qParamInProof_5, -⟩ := hm.integral (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨f1, f2, f3Impl⟩ := o.field N E (AlgebraicClosure E) (inrBound (gen G))
  have hP' : P = (inrBound (gen G)).map (map (algebraMap E (AlgebraicClosure E))) := by
    rw [(o.sat N E (gen G)).2.1] at f2
    rw [← f2]
    exact Ideal.ext qParamInProof_5
  refine RootsMapLeOfMaxLeRightTheory.sMemEval x l hp.one hp.top (inrBound (gen G)) hp.specIdentity.2 P (fun f => ?_) (fun u v β h => ?_) α hα
  · rw [hP', ← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := RootsMapLeOfMaxLeRightTheory.proj E (AlgebraicClosure E)
    obtain ⟨g, h1, h2⟩ := f3Impl (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [← hP', Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, RootsMapLeOfMaxLeRightTheory.const π 1 (g 0) (h1 0), RootsMapLeOfMaxLeRightTheory.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end ProjectiveVarieties
