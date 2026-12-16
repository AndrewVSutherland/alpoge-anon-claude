import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.RelativeForm.Height2
import P.AbcRelativeForms.TowerExponentBounds.MaxStep
import P.NumberFieldAbc.HasseDerivatives.FibreSymbols
import P.NumberFieldAbc.UniformEffectiveAlgebra.PointLaurentSeries
import P.NumberFieldAbc.RelativeForm.ExistsEtaleChart
import P.NumberFieldAbc.RelativeForm.LeTransMulLeMulOfNonnegLeft
import P.NumberFieldAbc.RelativeForm.Matrix
import P.NumberFieldAbc.RelativeForm.MvPolynomialFactorial
import P.NumberFieldAbc.RelativeForm.FIdentityArithmetic
import P.NumberFieldAbc.RelativeForm.ArithmeticSubmoduleMatrix
import P.NumberFieldAbc.DenominatorBounds.ShortFilter
import P.NumberFieldAbc.RelativeForm.CutUniv
import P.NumberFieldAbc.RelativeForm.TotalDegreeCard

namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.Variants Arithmetic.Variants.Toolkit Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.RelativeForm

structure BirationalData : Prop where
  specIdentity : RelativeFormEffectiveFormCondition_2
  algebra : RelativeFormEffectiveFormCondition
  wide : RelativeFormEffectiveFormCondition_3
  univInProof : EffectiveFormRelativeFormCondition
  input : TaylorExpansionEffectiveForm
  chain : EffectiveFormExplicitInequalities_2
  primeCharP_3 : NcardConditionCardConditionCondition
  mvPolynomialInProof_50 : PhaseSurjectiveSurjectivePhaseData
  linear : ArithmeticFixedDegreeCondition_9
  inverse : AddSubgroupMvPolynomialCondition
  normLePow : MvPolynomialTotalDegreeCondition_15
  existsMvPolynomialAeval_3 : ArithmeticFixedDegreeCondition_2
  normal : ArithmeticFixedDegreeCondition_10
  chartImpl : ArithmeticFixedDegreeCondition_16
  polyInProof_3 : PrimeCharPCondition_34
  midCells : ArithmeticFixedDegreeCondition
  lLeSubring : LenConditionCardConditionCondition
  plain : CardConditionLenConditionCondition_2
  kinds : CardConditionLenConditionCondition_5
  leafInProof : CardConditionLenConditionCondition_4
  decomposition : MatrixLeadCondition
  cardBound_3 : CardConditionLenConditionCondition
  small : CardConditionLenConditionCondition_3
  step : AbcRelativeFixedDegreeCondition_2
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCondition

theorem leafClear (s : BirationalData) : NumberFieldRelativeInequalityAt_4 := by
  have leaf : ∀ {P}, IntermediateFieldSubmoduleMatrixData P → P (existsLogCard 0 1) := fun h => h 0 _ _ (bGtPowLePowRight (i := 0) arithmeticInProof_17)
  have clear := WittTaylorExpansion.aevalIdentity_54 arithmeticSubmoduleMatrix
  have span := UniformlyEncardCondition.monotoneWittVector
  have den := MemSingletonMulMulHeightFunProdEqTheory.hnElim hnormValuePos
  have lin := s.linear s.mvPolynomialInProof_50
  exact s.small valueNonnegUnfold arithmeticInProof_17 span (s.primeCharP_3 heightOneSpectrumValuation_7 arithmeticInProof_101)
    (s.lLeSubring span lin (s.existsMvPolynomialAeval_3 span lin s.normLePow) (s.normal span s.mvPolynomialInProof_50 lin s.inverse)
      (s.chartImpl span s.mvPolynomialInProof_50 lin) s.polyInProof_3 _ (s.midCells span arithmeticInProof_17 fun a =>
        clearElim clear WittCoordinateVanishing.elim a _ _ (bGtPowLePowRight (i := 0) arithmeticInProof_17)))
    (s.plain boundedDegree_2)
    (s.cardBound_3 arithmeticInProof_17 boundedDegree_2 den (leaf HeightResidueShortCoversData.hstepAeval) One.aEqEmpty
      (s.kinds (elimLogPos hnormUnits) (finrankInfinitePlace hnormValuePos))
          (s.leafInProof den) s.decomposition)
    (s.chain valueNonnegUnfold arithmeticInProof_17 den boundedDegree_2 (leaf shortFilter.2.2)
        (leaf HeightResidueShortCoversData.hstepHsize)
      (leaf HeightResidueShortCoversData.hstepAeval) (s.input span clear)
      (s.univInProof valueNonnegUnfold arithmeticInProof_17 (hgFinrankExp hnormUnits)
          (leaf HeightResidueShortCoversData.hGGAsSum)
        (s.wide valueNonnegUnfold arithmeticInProof_17 (leaf (maxStep boundedDegreeCardIdentity)))
        (s.algebra arithmeticSubmoduleMatrix span (s.specIdentity span))))

theorem abcRelativeFixedDegree (s : BirationalData) : AbcRelativeFixedDegree :=
  have fibre := UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17
  s.algebraicIndependentGtIdeal valueNonnegUnfold arithmeticInProof_17 (cutUniv PrimeCharPCondition.aevalEqRange)
    (fun d => hstepHsize_2 d _ _ (bGtPowLePowRight (i := 2) arithmeticInProof_17) (bGtSuccPos fibre d fibre.root 1)
      (parametersBGt fibre d 0))
    lmulCharpoly_2 (s.step valueNonnegUnfold arithmeticInProof_17 basisCard
      (fun d => inlInr_28 hstepPowerSeries d _ _ (bGtPowLePowRight (i := 2) arithmeticInProof_17)
          (bGtSuccPos fibre d fibre.height 1)
        (parametersBGt fibre d 0))
      totalDegreeCard lmulCharpoly_2
      (rootsInProof_3 ⟨hcongStepHunitOrder, lmulCharpolyPowerSeries, fIdentityArithmetic, algebraicClosureArithmetic, toAlgebraOfAlgebraMapEq,
          keyMaximalIdeal, subNeZeroFinitePlace,
        ClsPrimesCondition.finitePlaceRangeFilter, ClsPrimesCondition.linearPlace, mvPolynomialFactorial⟩) (leafClear s))

end Arithmetic.FixedDegree
