import P.ShafarevichVarieties.NonIsotrivialFamilies.ExplicitBounds
import P.ShafarevichVarieties.NonIsotrivialFamilies.GoodReduction
import P.ShafarevichVarieties.NonIsotrivialFamilies.MvPolynomialIdealCondition

namespace SmoothHypersurfaces

theorem szpiro_2 (hm : ProjectiveVarietiesCondition_4) (l : TangentTangentSmoothHypersurfaces) (g : ComponentsSummandData) (x : FramesData) : MatrixHcritCondition ∧ ComputableNumberFieldCondition_2 ∧ ComputableMvPolynomialCondition ∧
    Quantitative.SzpiroImpl ∧ Quantitative.NumberFieldHeightOneSpectrum_2 ∧ Quantitative.CharZeroIsAlgClosedCondition_25 ∧ Quantitative.MvPolynomialIdealCondition_3 :=
  have h := szpiro hm l g x explicitBounds_15
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2.2, h.2.1⟩

end SmoothHypersurfaces
