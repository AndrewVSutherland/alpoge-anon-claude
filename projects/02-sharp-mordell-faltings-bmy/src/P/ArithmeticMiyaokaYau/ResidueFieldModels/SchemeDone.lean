import P.ArithmeticMiyaokaYau.ResidueFieldModels.ValDual
import P.ArithmeticMiyaokaYau.ResidueFieldModels.EvalDistinct
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ClosedCondition2
import P.ArithmeticMiyaokaYau.ResidueFieldModels.GermConditionModule
import P.ArithmeticMiyaokaYau.ResidueFieldModels.GamSubmodule2Lam
import P.ArithmeticMiyaokaYau.ResidueFieldModels.CenterInvariant
import P.ArithmeticMiyaokaYau.ResidueFieldModels.DetLog
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HdiscConstConst
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ToidealMvPowerSeries
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ClosedCondition4
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ArithmeticScheme
import P.ArithmeticMiyaokaYau.ResidueFieldModels.GenericPointStalkSpecializes
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ToFunToRingEquiv
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HgoodIsDiscreteValuationRing
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsDiscreteValuationRingLinear
import P.ArithmeticMiyaokaYau.ResidueFieldModels.UnfoldLintegralMonoAe
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsAlgClosedHt
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsDiscreteValuationRingHrest
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ExistsMatrixTrace
import P.ArithmeticMiyaokaYau.ResidueFieldModels.InjectiveAlgebraMap16Pull
import P.ArithmeticMiyaokaYau.ResidueFieldModels.NonunitsGalRestrict
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HtIsFunctionField
import P.ArithmeticMiyaokaYau.ResidueFieldModels.Invariant
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ClosedCondition3
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.MvPolynomialField
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ClosedCondition
import P.ArithmeticMiyaokaYau.ResidueFieldModels.Constants
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsAlgClosedLift

namespace Arithmetic.Parshin.Scheme

structure ClsPrimesCondition : Prop where
  schemeInProof_5 : NumberFieldSmoothCurveCondition_11
  schemeInProof_10 : AlgebraMapRationalPointCondition
  detIdentityLeM : GroundNumberFieldCondition
  schemeInProof_8 : AlgebraMapCondition_15
  schemeInProof_3 : SubmoduleSpanCondition_13
  schemeInProof_4 : SubfieldValuationSubringCondition
  schemeInProof_9 : NumberFieldSmoothCurveCondition_15
  schemeInProof_6 : MvPolynomialFinrankCondition
  towerImpl : TowerConstantsImpl
  valuationConditionIff : MatrixLinearIndependentCondition
  schemeInProof_11 : FinitePlaceValuationSubringCondition
  schemeInProof_7 : NumberFieldSmoothCurveCondition_5

theorem evalEqUniv_2 (k : CMFieldPropertiesCentreSmoothCurve) (c : FunctionFieldCurves.CardInjectiveSupportMonomialPrimes) : ClsPrimesCondition :=
  have hClosedConditionIdentity : UnitIsUnitPosEuclideanDomainData := closedCondition
  have hClosedConditionIdentity_7 : DerivationFiniteTypeCondition := closedCondition_6 k
  have hClosedConditionIdentity_4 : IsDomainDerivationCondition := closedCondition_5 k
  have hClosedConditionIdentity_2 : PerfectFieldENatCondition := closedCondition_16
  have hHdiscConstIdentity : AlgebraicNumbersGenusCondition := hdiscConst k hClosedConditionIdentity
  have hScheme : ModelSubmoduleCondition := isDiscreteValuationRingLinear hClosedConditionIdentity hHdiscConstIdentity
  have hClosedConditionIdentity_11 : SubgroupSubalgebraCondition := closedCondition_15
  have hClosedConditionIdentity_3 : ProjectivizationInfiniteCondition := closedCondition_7
  have hClosedIdentity_5 : ClosedImpl := closedCondition_8 hClosedConditionIdentity hClosedConditionIdentity_3
  have hRootArithmeticIdentity : ModelValuationSubringFieldAdjoinData := rootArithmetic
  have hScheme_4 : SmoothCurveValuationSubringCondition_2 := hrangeToAlgebra k
  have hGenDataIdentity : GenData := isDiscreteValuationRingHrest k hClosedConditionIdentity hClosedConditionIdentity_7 hClosedConditionIdentity_4 hRootArithmeticIdentity hScheme_4
  have hScheme_5 : MatrixLinearIndependentCondition := germCondition k hClosedConditionIdentity hClosedConditionIdentity_2 hGenDataIdentity
  have hScheme_6 : NumberFieldSmoothCurveCondition_5 := hgoodIsDiscreteValuationRing k hClosedConditionIdentity
  have hScheme_9 : NumberFieldSmoothCurveCondition_11 := mvPolynomialField k
  have hClosedConditionIdentity_5 : GroundNumberFieldCondition := closedCondition_3 k
  have hClosedConditionIdentity_9 : AlgebraMapCondition_15 := closedCondition_4 c k
  have hClosedConditionIdentity_10 : SubmoduleSpanCondition_13 := closedCondition_9 c hClosedConditionIdentity_5 hClosedConditionIdentity_9
  have hClosedConditionIdentity_6 : SubfieldValuationSubringCondition := closedCondition_12
  have hClosedConditionIdentity_8 : ValuationSubringAbsoluteValue := closedCondition_10 hClosedConditionIdentity hClosedConditionIdentity_3 hClosedConditionIdentity_5 hClosedConditionIdentity_6
  have hGamSubmoduleIdentity : FinitePlaceValuationSubringCondition := gamSubmodule_2 hClosedConditionIdentity hScheme hClosedConditionIdentity_11 hClosedIdentity_5 hClosedConditionIdentity_10 hClosedConditionIdentity_8
  have hScheme_2 : PolynomialAlgebraMapCondition_3 := unfoldLintegralMonoAe k
  have hScheme_8 : AlgebraMapRationalPointCondition := isAlgClosedHt c k hScheme_2
  have hScheme_7 : MvPolynomialFinrankCondition := injectiveAlgebraMap_16 hClosedConditionIdentity_5
  have hScheme_3 : NumberFieldSmoothCurveCondition_15 := htIsFunctionField k
  have hTowerConstantsIdentity_2 : TowerConstantsImpl := isAlgClosedLift c k
  ⟨hScheme_9, hScheme_8, hClosedConditionIdentity_5, hClosedConditionIdentity_9, hClosedConditionIdentity_10, hClosedConditionIdentity_6, hScheme_3,
    hScheme_7, hTowerConstantsIdentity_2, hScheme_5, hGamSubmoduleIdentity, hScheme_6⟩

theorem done : CMFieldPropertiesCentreSmoothCurve → FunctionFieldCurves.CardInjectiveSupportMonomialPrimes → (∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g) → NumberFieldWeierstrassCurveCondition_5 → NumberFieldSmoothCurveCondition_6 :=
  valDual closedCondition closedCondition_6 closedCondition_5 closedCondition_16 hdiscConst isDiscreteValuationRingLinear closedCondition_15 closedCondition_7 closedCondition_8 rootArithmetic
    hrangeToAlgebra isDiscreteValuationRingHrest germCondition hgoodIsDiscreteValuationRing mvPolynomialField closedCondition_3 closedCondition_4 closedCondition_9 closedCondition_12 closedCondition_10 gamSubmodule_2 unfoldLintegralMonoAe
    isAlgClosedHt injectiveAlgebraMap_16 htIsFunctionField isAlgClosedLift arithmeticScheme

end Arithmetic.Parshin.Scheme
