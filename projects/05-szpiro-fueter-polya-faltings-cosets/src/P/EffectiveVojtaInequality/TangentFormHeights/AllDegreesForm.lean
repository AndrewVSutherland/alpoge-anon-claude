import P.EffectiveVojtaInequality.TangentFormHeights.UnivCondition
import P.EffectiveVojtaInequality.TangentFormHeights.DualCondition
import P.EffectiveVojtaInequality.TangentFormHeights.ToSquareBlock
import P.EffectiveVojtaInequality.TangentFormHeights.CastSuccEqLast2
import P.EffectiveVojtaInequality.TangentFormHeights.HcoeffHk
import P.EffectiveVojtaInequality.TangentFormHeights.Split
import P.EffectiveVojtaInequality.TangentFormHeights.CastSuccEqLast
import P.EffectiveVojtaInequality.TangentFormHeights.AevalHspan
import P.EffectiveVojtaInequality.TangentFormHeights.HnormOptionEquivLeft
import P.EffectiveVojtaInequality.TangentFormHeights.ProdMax
import P.EffectiveVojtaInequality.TangentFormHeights.DualVertical
import P.BombieriLangHeights.AmpleCotangent.UnfoldMatrixIdealSubalgebra
import P.EffectiveVojtaInequality.TangentFormHeights.MvPolynomialEqD
import P.EffectiveVojtaInequality.TangentFormHeights.HzeroInfiniteSelMatrix
import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition2
import P.EffectiveVojtaInequality.TangentFormHeights.PivotPivotCard
import P.EffectiveVojtaInequality.TangentFormHeights.EffectiveFormSubalgebra
import P.EffectiveVojtaInequality.HeightBounds.KeyMvPolynomial
import P.EffectiveVojtaInequality.HeightBounds.IsEmptyInr
import P.EffectiveVojtaInequality.HeightBounds.LeadCard3
import P.EffectiveVojtaInequality.HeightBounds.ErrCondition
import P.EffectiveVojtaInequality.TangentFormHeights.RootEuler
import P.EffectiveVojtaInequality.HeightBounds.Valuation

noncomputable section
namespace Arithmetic.TangentFormHeights
open V V.valuationInProof

theorem localResolutionDataNeZero : ExplicitInequalitiesImpl := fun rangeMemNonunits 𝒟 e B C h =>
  pivotPivotCard unfoldMatrixIdealSubalgebra (arithmeticCondition_85 (hzeroInfiniteSelMatrix mvPolynomialEqD)) rangeMemNonunits 𝒟 e B C
    (dualVertical dualCondition toSquareBlockInProof hderivHbase hcoeffHk hcardHG aIdentityLeTrans
      (prodMax aevalHspan hnormOptionEquivLeft) rangeMemNonunits 𝒟 e B C h)

theorem normalLeadLeadCard : ArithmeticCondition_425 :=
  normalLead keyMvPolynomial_7 isEmptyInr_2 leadCard_4 errCondition_4 rootEuler
    (componentsExit intersectionComponents exit) arithmeticValuation hzeroSingle

theorem iocLeB (h : PairNumberFieldCondition_2 Set.univ fun C L => C * (1 + L)) : UniformImpl :=
  abcStatementUniform localResolutionDataNeZero normalLeadLeadCard h

theorem elimInProof_3 (h : ∀ d, PairNumberFieldCondition_2 {d} fun C L => L + C) : CosSinDistCondition :=
  computableCurves localResolutionDataNeZero normalLeadLeadCard h

theorem rootInProof_2 (h : IsWeightedHomogeneousLogHeightTheory.ComputableCondition) : ComputableNumberFieldCondition :=
  schemeSettingTop localResolutionDataNeZero univCondition computable_liftedBounds h

theorem allDegreesForm_2 {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : MvPolynomialCardCondition_21 True Set.univ e (fun n _ => B n) C) :
    AllDegreesFormImpl :=
  allDegreesForm localResolutionDataNeZero h

end Arithmetic.TangentFormHeights
