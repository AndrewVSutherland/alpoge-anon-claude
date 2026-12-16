import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.IdealIsHomogeneous
import P.ShafarevichVarieties.FlatIntegralModels.Clear

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.W

theorem smoothHypersurfacesEffectiveForm : CramerGeneratesSolutionsGlobalData → SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition → ModelCondition → IsDomainIsDiscreteValuationRing_2 → CutOutInWeightImpl := by
  intro o _ _ ld N n d a b K _ _ O I hO hM _ q G hG hr hz
  have := (OverIndepCondition.isPrimeIffEval hM).1
  obtain ⟨L, _, ψ, ξ, hξ⟩ := submoduleInProof_24.specIdentity I
  exact OverIndepCondition.rangeEqIdeal o.sat o.gen o.adjoinEqTop_2 hM ψ ξ hξ G hG hr hz fun k _ φ ι κ x hx h0 =>
    ld N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (Ideal.subset_span ⟨ι j, rfl⟩)) h0

end ProjectiveVarieties.W
