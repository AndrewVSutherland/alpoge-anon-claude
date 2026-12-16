import P.ArithmeticHyperbolicity.AnalyticStepProofs.ExistsLift
import P.ArithmeticHyperbolicity.GeneralTypeModels.ComapSubmodule
import P.ArithmeticHyperbolicity.GeneralTypeModels.CoefficientNormHTdef
import P.ArithmeticHyperbolicity.GeneralTypeModels.IsAlgebraicIntermediateField
import P.ArithmeticHyperbolicity.GeneralTypeModels.ExistsMaxImageUniv
import P.ArithmeticHyperbolicity.GeneralTypeModels.LocalRingChart
import P.ArithmeticHyperbolicity.GeneralTypeModels.HOChart
import P.ArithmeticHyperbolicity.GeneralTypeModels.ProjectiveVarietiesMap
import P.ArithmeticHyperbolicity.GeneralTypeModels.EvalDistinctZeroDiv
import P.ArithmeticHyperbolicity.GeneralTypeModels.BaseFieldMapToValuationSubring
import P.ArithmeticHyperbolicity.GeneralTypeModels.IsHomogeneousEqEval
import P.ArithmeticHyperbolicity.GeneralTypeModels.MvPolynomialTotalDegree
import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumFinSuccEquiv
import P.ArithmeticHyperbolicity.GeneralTypeModels.FinrankBound
import P.ArithmeticHyperbolicity.GeneralTypeModels.TrdegCentre
import P.ArithmeticHyperbolicity.GeneralTypeModels.HdiffHspan
import P.ArithmeticHyperbolicity.GeneralTypeModels.UnfoldCharZero
import P.ArithmeticHyperbolicity.GeneralTypeModels.LtOrGtOfNePowDistinct
import P.ArithmeticHyperbolicity.GeneralTypeModels.AlgebraicIndependentMap
import P.ArithmeticHyperbolicity.GeneralTypeModels.HdiffHchain
import P.ArithmeticHyperbolicity.GeneralTypeModels.Bound
import P.ArithmeticHyperbolicity.GeneralTypeModels.UnfoldArithmetic
import P.ArithmeticHyperbolicity.GeneralTypeModels.SumBoundParameters
import P.ArithmeticHyperbolicity.GeneralTypeModels.LevelDistinct
import P.ArithmeticHyperbolicity.GeneralTypeModels.Reindex
import P.ArithmeticHyperbolicity.GeneralTypeModels.CenterInvariant
import P.ArithmeticHyperbolicity.GeneralTypeModels.EssFiniteTypeIntermediateField
import P.ArithmeticHyperbolicity.GeneralTypeModels.AlgebraMapIdentity
import P.ArithmeticHyperbolicity.GeneralTypeModels.SubalgebraMapToValuationSubring
import P.ArithmeticHyperbolicity.GeneralTypeModels.CentreBaseField
import P.ArithmeticHyperbolicity.GeneralTypeModels.UniformPointsTwo
import P.ArithmeticHyperbolicity.GeneralTypeModels.UniformPoints
import P.ArithmeticHyperbolicity.GeneralTypeModels.Coeff
import P.ArithmeticHyperbolicity.GeneralTypeModels.QuotientHpres
import P.ArithmeticHyperbolicity.GeneralTypeModels.SupportDegree2Hom
import P.ArithmeticHyperbolicity.GeneralTypeModels.ChartChartMembership
import P.ArithmeticHyperbolicity.GeneralTypeModels.Tower
import P.ArithmeticHyperbolicity.GeneralTypeModels.MvPolynomial2
import P.ArithmeticHyperbolicity.GeneralTypeModels.NatDegreeNeEval
import P.ArithmeticHyperbolicity.GeneralTypeModels.AlgebIdentity
import P.ArithmeticHyperbolicity.GeneralTypeModels.MvPolynomialIsHomogeneousX
import P.ArithmeticHyperbolicity.GeneralTypeModels.ImageIdeal
import P.ArithmeticHyperbolicity.GeneralTypeModels.HdenseUnfoldHom
import P.ArithmeticHyperbolicity.GeneralTypeModels.MvPolynomial
import P.ArithmeticHyperbolicity.GeneralTypeModels.AlgebraMapCountConditionMap
import P.ArithmeticHyperbolicity.GeneralTypeModels.SmoothOpens
import P.ArithmeticHyperbolicity.GeneralTypeModels.PowEqDet

open Arithmetic.V.SchemeSetting

namespace Arithmetic.GeneralTypeModels

theorem filterInProof_2 : BirationalData where
  trdeg := isAlgebraicIntermediateField_9
  centre := existsMaxImageUniv
  discrete := localRingChart
  explicitInequalities_2 := hOChart
  qMemAlgebraMap := projectiveVarietiesMap_2
  finiteSupport := evalDistinctZeroDiv
  restriction := valuationSubringMemComap
  refine := opensIsAffineOpen
  dependent := mvPolynomialTotalDegree_3
  cellsInProof_3 := algebraMapChart
  arithmeticCondition_46 := arithmeticCondition_100
  detNePow := trdegCentre
  valueIdentity := hdiffHspan
  expand := unfoldCharZero_2
  chain := ltOrGtOfNePowDistinct
  insertDistinct_2 := algebraicIndependentMap
  arithmeticCondition_97 := hdiffHchain
  order := projectiveVarietiesSmooth_2
  arithmeticCondition_88 := unfoldArithmetic_2
  baseFieldInProof_3 := sumBoundParameters
  implicitInProof := unfoldLab
  langInProof := valuationValuation_2
  arithmeticCondition_57 := hderivLiftIsTranscendenceBasis
  baseFieldInProof_7 := essFiniteTypeIntermediateField_2
  baseField := xMembership_31
  arithmeticCondition_101 := hYUniv
  integralExistsLift_2 := centreBaseField
  integralExistsLift_3 := uniformPointsTwo
  integralExistsLift_4 := uniformPoints_91
  integralExistsLift_12 := intermediateFieldAdjoin_36
  baseFieldInProof_9 := injectiveInjectiveIffMapEqZero
  idealEqZero := supportDegree_2
  simple := chartChartMembership
  baseFieldInProof_6 := primeComplInProof
  definition := isNoetherianNoetherian_2
  arithmeticCondition_71 := trdegSimple
  constants := liftIsAlgClosureMap
  opensInProof := mvPolynomialIsHomogeneousX
  baseFieldInProof_8 := imageIdeal
  baseFieldInProof := hdenseUnfold
  transfer := heightTransfer_3
  arithmeticCondition_118 := smoothOpens_2
  integralExistsLift := smoothOpens
  integralExistsLift_9 := ratFuncCoeff

theorem integralFilter_4 : NumberFieldFunctionFieldCondition := (integralInProof_4 existsLift filterInProof_2).1

theorem integralExistsLift_13 : CharZeroModelCondition_18 := (integralInProof_4 existsLift filterInProof_2).2.1

theorem integralExistsLift_7 : CharZeroModelCondition_24 := (integralInProof_4 existsLift filterInProof_2).2.2.1

theorem integralExistsLift_14 : CharZeroModelCondition_21 := (integralInProof_4 existsLift filterInProof_2).2.2.2.1

theorem integralExistsLift : NumberFieldFinrankCondition_40 := (integralInProof_4 existsLift filterInProof_2).2.2.2.2.1

theorem integralExistsLift_3 : CharZeroModelCondition_7 := (integralInProof_4 existsLift filterInProof_2).2.2.2.2.2.1

theorem integralExistsLift_4 : CharZeroModelCondition_13 := (integralInProof_4 existsLift filterInProof_2).2.2.2.2.2.2.1

theorem integralExistsLift_9 : ModelLevelCondition := (integralInProof_4 existsLift filterInProof_2).2.2.2.2.2.2.2.1

theorem integralExistsLift_12 : CharZeroTranscendentalCondition_16 := (integralInProof_4 existsLift filterInProof_2).2.2.2.2.2.2.2.2.1

theorem integralExistsLift_2 : CharZeroModelCondition_5 := (integralInProof_4 existsLift filterInProof_2).2.2.2.2.2.2.2.2.2

theorem chainExistsLift : CharZeroModelCondition_20 :=
  have chain := ltOrGtOfNePowDistinct existsLift.differentials
  have valueIdentity := hdiffHspan existsLift.differentials existsLift.generate
  intermediateFieldTopEquiv existsLift.differentials chain
    (sumBoundParameters localRingChart
      (projectiveVarietiesMap_2 existsLift.smoothEtaleChart existsLift.baseFieldInProof_2 existsLift.baseFieldInProof_5) valueIdentity unfoldCharZero_2
      (hdiffHchain existsLift.differentials chain) (projectiveVarietiesSmooth_2 mvPolynomialTotalDegree_3) (unfoldArithmetic_2 localRingChart))
    integralExistsLift_2
    (smoothOpens_2 (trdegSimple isAlgebraicIntermediateField_9 (chartChartMembership existsLift.parameters supportDegree_2)
      (primeComplInProof valueIdentity injectiveInjectiveIffMapEqZero supportDegree_2) isNoetherianNoetherian_2) liftIsAlgClosureMap mvPolynomialIsHomogeneousX)
    imageIdeal

theorem iffArithmetic_2 (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (h : Nonempty (Model L K)) :
    IntermediateFieldCondition_4 L K ↔ BombieriLang.IndependentRatiosValuationSubring_2 L K := (integralExistsLift_4 L K h).1

theorem intermediateFieldAdjoin_47 (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t u x y : K)
    (h : SubmoduleSubmoduleCondition_3.SubmoduleMatrixMemIncData L t u x y) : ModelHasTrdegCondition_3 (IntermediateField.adjoin L {t}) := by
  refine integralExistsLift_12 L K t (h.2.1.transcendental 0) fun O hO => SubmoduleSubmoduleCondition_3.coefficientNormHTdef K O t u 1 x y 1 ?_
    (Or.inr one_ne_zero) (Or.inr (Or.inr one_ne_zero)) h.2.2
  have h₁ := (O.valuation_le_one_iff _).2 (hO 6)
  have h₂ := (O.valuation_le_one_iff _).2 (hO 6⁻¹)
  have h₃ : O.valuation (algebraMap L K 6) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (by norm_num))
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h₃)] at h₂
  simpa only [map_ofNat] using le_antisymm h₁ h₂

end Arithmetic.GeneralTypeModels
