module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ChartAlgebraMapCondition
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroupCover

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem GroupMapIdProjData.univSupGroupCover (hF : PrimeCharPCondition_21) (hρ : Homogeneous ρ) {T : MvPolynomialGroupMapIdDualNumberData ρ}
    (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) {t : ℕ} (X : GroupMapIdProjData T t) (hX : X.PrimeWittVectorCondition_13) : X.MvPolynomialHomogeneousCondition_7 := by
  obtain ⟨D⟩ := GroupMapIdProjData.univSup_10 hT hX
  exact D.groupCover hF hρ hT

end Corollaries.LogCotangent
