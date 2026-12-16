import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ArithmeticSchemeSetting
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Restrict
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Points2
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.FormallyUnramifiedIdeal
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ValuationSubringValuationSubringAt
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ClosedPointIsZariskiLocalAtSource
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Tangent2
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ExistsIsAffineOpenMemAndSubsetMv
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Chart2
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.HTsubHTcard
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.SigmaMkInjectiveAsIdeal
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ReduceSpecIdentity
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Irreducible

namespace Arithmetic.Parshin.SchemeSetting

theorem hqAlgebraize_2 (k : SchemeBranchSmoothCurveIntegralData) : ValuationSubringIsDiscreteCondition_2 := irreducibleAppLE k hqAlgebraize existsIsAffineOpenMemAndSubsetMv

theorem appIdentityFibreFlat (k : SchemeBranchSmoothCurveIntegralData) : NodeIdentities :=
  fieldAlgebraMap k.appIdentity_4 (fibreFlat k) (reduceSpecIdentity k.appIdentity_4 (fibreFlat k)) hqAlgebraize (formallyUnramifiedIdeal_3 k) existsIsAffineOpenMemAndSubsetMv


theorem fibreFlatIntegralCondition_2 (k : SchemeBranchSmoothCurveIntegralData) : NumberFieldSmoothCurveCondition_25 :=
  isDiscreteValuationRingLocal_2 k (fibreFlat k) (integralCondition k (fibreFlat k)) (appIdentityFibreFlat k) (hTsubHTcard k.appIdentity_4 (fibreFlat k) (appIdentityFibreFlat k))

theorem fibreFlatIntegralCondition (k : SchemeBranchSmoothCurveIntegralData) : NumberFieldSmoothCurveCondition_18 := isDiscreteValuationRingLocal k (fibreFlat k) (integralCondition k (fibreFlat k)) (appIdentityFibreFlat k)
  (hTsubHTcard k.appIdentity_4 (fibreFlat k) (appIdentityFibreFlat k)) (hUHV k) (hqAlgebraize_2 k) (fibreFlatIntegralCondition_2 k)

theorem appIdentityFibreFlat_2 (k : SchemeBranchSmoothCurveIntegralData) : MatrixConditionFinrankCondition := finHeightOneSpectrum (appIdentityFibreFlat k) (fibreFlatIntegralCondition k)
  (valuationSubringValuationSubringAt k.appIdentity_4 (fibreFlat k) (reduceSpecIdentity k.appIdentity_4 (fibreFlat k)) (hUHV k))

theorem arithmeticSchemeSetting_7 (k : SchemeBranchSmoothCurveIntegralData) : ArithmeticSchemeSettingCondition_2 := arithmeticSchemeSetting_15 (arithmeticSchemeSetting_10 k) (arithmeticSchemeSetting_11 k) (fibreFlatIntegralCondition k) (appIdentityFibreFlat_2 k)

theorem arithmeticSchemeSetting_17 (k : SchemeBranchSmoothCurveIntegralData) : ArithmeticConditionCondition_47 := arithmeticSchemeSetting_13 (arithmeticSchemeSetting_7 k) (fibreFlatIntegralCondition k)

end Arithmetic.Parshin.SchemeSetting
