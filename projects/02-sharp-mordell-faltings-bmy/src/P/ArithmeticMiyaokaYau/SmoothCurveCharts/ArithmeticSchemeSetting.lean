import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ValuationSubringAtPrimeEqValuation
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.AdjoinSimpleGen
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.AddMem
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ProperCompactSpace
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.TransitionMap
import P.ArithmeticMiyaokaYau.ResidueFieldModels.SchemeClosedCondition
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.SchemeGenus
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.SubmoduleSubsetSpan
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.SubmoduleSpan
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ValuePosStarIdentity
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.FibreFlatGen
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.CoeffEqSupport
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ExpBound
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.AlgebraMapCodRestrictFlat
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IntegralCondition
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ArithmeticSchemeSetting6Lift
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Chart6
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.IntegralCondition
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.CellLeExp
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HKLinearIndependentFinCons
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.HDHd
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.EmbeddingMkEmbedding
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.LinearCombinationInj

namespace Arithmetic.Parshin.SchemeSetting

theorem algebraMapMemEval (k : SchemeBranchSmoothCurveIntegralData) : LatticeIndexCardCarrierCoordinate :=
  have int := fibreFlat k
  have oneLtCast := integralCondition k int
  have evalEqFderiv := properCompactSpace k int
  have hSec_4 := schemeClosedCondition k
  have sec := genMulMem k valuationSubringAtPrimeEqValuation hSec_4
  have weierstrassPIdentity := isDiscreteValuationRingLinear k sec (arithmeticSchemeSetting_6 k) (adjoinSimpleGen k.appIdentity_4)
  have ind := submoduleSpanInProof_8 valuationSubringAtPrimeEqValuation
  have valuationBound_15 := submoduleSubsetSpan_6 k (transcendentalIsAlgebraic k.appIdentity_4) (lintegralCongrTsumCongr k.appIdentity_4)
  have hIntIdentity_4 := integralCondition_2 k int oneLtCast evalEqFderiv sec
  ⟨k, transLe k valuationSubringAtPrimeEqValuation, hdHD valuationSubringAtPrimeEqValuation valuationBound_15 (hdHD_3 k),
    hdHD_2 valuationSubringAtPrimeEqValuation weierstrassPIdentity (algebraMapPowNeZero k hSec_4 (algebraMapCodRestrict k.appIdentity_4 valuationSubringAtPrimeEqValuation) sec) ind valuationBound_15 valuePosStarIdentity (hdHD_3 k), hIntIdentity_4, weierstrassPIdentity, ind,
    linearCombinationInj valuationSubringAtPrimeEqValuation ind, valuationBound_15, valuePosStarIdentity, presheafInProof k.appIdentity_4, schemeGenus k, integralCondition_6 k int oneLtCast evalEqFderiv sec weierstrassPIdentity hIntIdentity_4⟩

theorem arithmeticSchemeSetting_8 (k : SchemeBranchSmoothCurveIntegralData) : SectionIdentities := (algebraMapMemEval k).arithmeticSchemeSetting_8

theorem arithmeticSchemeSetting_14 (k : SchemeBranchSmoothCurveIntegralData) : DegreeIdentities := fieldIdentityIffFg (algebraMapMemEval k)

theorem arithmeticSchemeSetting_10 (k : SchemeBranchSmoothCurveIntegralData) : SubmoduleFieldFieldCondition := hsFieldIdentity (algebraMapMemEval k)

theorem arithmeticSchemeSetting_11 (k : SchemeBranchSmoothCurveIntegralData) : RankEq := finrankSubmoduleField (algebraMapMemEval k)

end Arithmetic.Parshin.SchemeSetting
