import P.FaltingsHeightBounds.SmoothModels.NumberFieldAbelianVarietyCondition
import P.FaltingsHeightBounds.SmoothModels.AlgebraicNumbers
import P.FaltingsHeightBounds.SmoothModels.MvPolynomial
import P.FaltingsHeightBounds.SmoothModels.CubicMvPolynomial

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual AlgebraicNumberSetting

theorem haveIBaseChange : NumberFieldWeierstrassCurveCondition_114 := by
  intro K _ W _
  haveI : (W.baseChange AlgebraicNumbers).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K AlgebraicNumbers)).IsElliptic
  obtain ⟨hprime, hvan, hsmooth, cardBaseChange⟩ := primePolynomialNonsingular (W.baseChange AlgebraicNumbers)
  obtain ⟨A, c, θ, -, hθ, hA⟩ := (NumberFieldWeierstrassCurveCondition_52.baseChangeGtPoint hprime hvan hsmooth).addBound_34
    (pointEval (W.baseChange AlgebraicNumbers) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, θ, NumberFieldWeierstrassCurveCondition_52.dimEqOne_2 A θ cardBaseChange,
    fun R _ e y hy => (hA R e y hy).trans (NumberFieldWeierstrassCurveCondition_52.mvPolynomialIff_16 hprime hvan hsmooth e y),
    fun P => ⟨(θ P).point.out, hθ P, (Quotient.out_eq _).symm⟩⟩

end Arithmetic.AbelianHeights.SmoothPlaces
