import P.VojtaSharpForm.GermDepthBounds.AdjoinRange3
import P.VarietiesOverNumberFields.LogWronskianCovers.LiftCondition
import P.VarietiesOverNumberFields.LogWronskianCovers.UnfoldPrime
import P.VarietiesOverNumberFields.LogWronskianCovers.ErrImp
import P.VarietiesOverNumberFields.KaehlerDifferentials.HspanHprimHrank2
import P.VarietiesOverNumberFields.LogWronskianCovers.ScalarColumnImage
import P.VarietiesOverNumberFields.LogWronskianCovers.HsmoothXNe
import P.VarietiesOverNumberFields.LogWronskianCovers.MvPolynomial

namespace Arithmetic.TowerBounds
open Arithmetic.V Arithmetic.DivisorialModels Arithmetic.TowerFactorials

theorem powGtErr {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h : ExplicitHeights.PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) A e err) :
    NumberFieldMvPolynomialCondition_91 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6) :=
  unfoldPrime PairForm.hsingSingle PairForm.haveIIdeal PairForm.hsmoothXNe
    (liftCondition_101 compactnessRegSpecialise.charpoly) (fun _ _ => logFormsAreDivisorial) A e err h

theorem towerCondition_6 : TowerCondition_10 := by
  have lang := computableCurvesFilter_2
  unfold TowerCondition_3 DivisorialModels.RegularPairCondition at lang
  have h := powGtErr lang
  beta_reduce at h
  exact h

theorem adjoinRange_12 : ArithmeticCondition_512 := errImp compactnessRegSpecialise.maximalIdealEqLog _ _ SharpForm.adjoinRange_8

end Arithmetic.TowerBounds
