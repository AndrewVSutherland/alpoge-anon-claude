import P.ShafarevichVarieties.LocalTrivialisations.ProjectiveVarieties
import P.ShafarevichVarieties.LocalTrivialisations.Submodule2

namespace parameterInProof
theorem nNeValuation : ProjectiveVarieties.TorsionImpl := ProjectiveVarieties.nNeValuation
theorem projectiveVarietiesSzpiroCondition : ProjectiveVarieties.SzpiroCondition := ProjectiveVarieties.projectiveVarietiesSzpiroCondition
theorem smoothHypersurfacesQuantitative_2 : ∀ a : ℕ, 0 < a → ProjectiveVarieties.MvPolynomialIdealCondition_3 a 0 := ProjectiveVarieties.submoduleInProof_496
theorem compactnessRegSpecialise : ∀ a b : ℕ, 0 < a → ProjectiveVarieties.ProjectiveVarietiesCondition_4 a b → (ProjectiveVarieties.NumberFieldHeightOneSpectrum_2 a b ∧ ProjectiveVarieties.SzpiroImpl a b) ∧ ProjectiveVarieties.MvPolynomialIdealCondition_3 a b := fun _ _ => ProjectiveVarieties.compactnessRegSpecialise
end parameterInProof
