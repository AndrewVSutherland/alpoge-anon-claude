import P.ShafarevichVarieties.AlternantForms.ProjectiveVarietiesDerive
import P.ShafarevichVarieties.HypersurfaceFiniteness.FramesData
import P.ShafarevichVarieties.HypersurfaceFiniteness.ArithmeticHyperbolic2
import P.ShafarevichVarieties.HypersurfaceFiniteness.Below2
import P.ShafarevichVarieties.HypersurfaceFiniteness.CharZeroAlgebraMapMap2
import P.ShafarevichVarieties.HypersurfaceFiniteness.SubringFieldMap
import P.ShafarevichVarieties.NonIsotrivialFamilies.SzpiroConjectureSharpOverField

namespace ProjectiveVarieties

theorem framesData : FramesData := ⟨arithmeticHyperbolic_5, belowInProof_11, subringFieldMap, charZeroAlgebraMapMap⟩

theorem compactnessRegSpecialise {a b : ℕ} (ha : 0 < a) (hm : ProjectiveVarietiesCondition_4 a b) : (NumberFieldHeightOneSpectrum_2 a b ∧ SzpiroImpl a b) ∧ MvPolynomialIdealCondition_3 a b :=
  szpiro ha hm SmoothHypersurfaces.domProjectiveVarieties SmoothHypersurfaces.framesData SmoothHypersurfaces.explicitBounds_15
    (Arithmetic.Hyperbolic.filterInProof_2.birationalInProof_6 SmoothHypersurfaces.explicitBounds_15.birationalInProof SmoothHypersurfaces.explicitBounds_15.openPartialHomeomorphEqTarget)
    (SmoothHypersurfaces.Hodge.injectiveIdentityMemBallIffNormMap SmoothHypersurfaces.Hodge.andMono) projectiveVarietiesSmooth domProjectiveVarieties projectiveVarietiesDerive framesData

end ProjectiveVarieties
