import P.NumberFieldHouses.RestrictionOfScalars.BoundedDegreeCardIdentity
import P.AbcRelativeForms.TowerExponentBounds.TowerFactorialCondition
import P.FixedDegreeWittMethod.BlowupSubstitution.EvalIdentityAevalCoeff
import P.AbcRelativeForms.GrowthFunctionSizes.DenCof
import P.AbcRelativeForms.GrowthFunctionSizes.PowBoundArithmetic
import P.AbcRelativeForms.GrowthFunctionSizes.Proj
import P.AbcRelativeForms.GrowthFunctionSizes.ClearElim
import P.AbcRelativeForms.GrowthFunctionSizes.HGGAsSum
import P.AbcRelativeForms.GrowthFunctionSizes.SuccIterateSuccApply
import P.AbcRelativeForms.GrowthFunctionSizes.HstepLogBound
import P.AbcRelativeForms.GrowthFunctionSizes.HstepHsize
import P.AbcRelativeForms.GrowthFunctionSizes.AddBoundNatDegree
import P.FixedDegreeWittMethod.CharacteristicPElimination.LeTransPowBound
import P.AbcRelativeForms.GrowthFunctionSizes.SizeCover
import P.AbcRelativeForms.GrowthFunctionSizes.PowBoundHnorm
import P.AbcRelativeForms.GrowthFunctionSizes.HstepAeval
import P.AbcRelativeForms.TaylorHenselLifting.CardUnit
import P.AbcRelativeForms.TaylorHenselLifting.SubsingletonOrNontrivial
import P.AbcRelativeForms.TaylorHenselLifting.AlgebraicClosureIdealMap
import P.AbcRelativeForms.TaylorHenselLifting.HCompSubring
import P.AbcRelativeForms.TaylorHenselLifting.HstepIsAdmissible
import P.AbcRelativeForms.TaylorHenselLifting.ClearHstep
import P.AbcRelativeForms.TaylorHenselLifting.HDPowBound
import P.AbcRelativeForms.TaylorHenselLifting.HstepCard
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.AbcRelativeForms.MinimalPolynomialModels.CardCardSum
import P.AbcRelativeForms.EtaleCharts.ExpSymConstantZero
import P.EffectiveVojtaInequality.VojtaBoundAssembly.AevalEqRange
import P.AbcRelativeForms.TaylorHenselLifting.FractionalIdealMulHeight
import P.ArithmeticVariants.UniformEffectiveAlgebra.BGtHeight
import P.AbcRelativeForms.EtaleCharts.HyPowerSeries
import P.AbcRelativeForms.EtaleCharts.FactorialBoundFactorial
import P.AbcRelativeForms.TaylorHenselLifting.Multiset
import P.AbcRelativeForms.TaylorHenselLifting.MatrixIsLowerTriangular
import P.AbcRelativeForms.TaylorHenselLifting.ExistsLift
import P.AbcRelativeForms.TaylorHenselLifting.MaxFactorial
import P.AbcRelativeForms.TaylorHenselLifting.RangeHGdef
import P.AbcRelativeForms.TaylorHenselLifting.PosPowerSeries
import P.AbcRelativeForms.TaylorHenselLifting.HasseDerivEval
import P.AbcRelativeForms.TaylorHenselLifting.MaxLeMaxLeRfl
import P.AbcRelativeForms.TaylorHenselLifting.SubNeZeroPos
import P.AbcRelativeForms.TaylorHenselLifting.HunitPowerSeries
import P.AbcRelativeForms.TaylorHenselLifting.PowerSeriesCoeff
import P.AbcRelativeForms.TaylorHenselLifting.PosMulNeZero
import P.AbcRelativeForms.TaylorHenselLifting.HunitOrder
import P.ArithmeticVariants.EtaleCoordinateSystems.HdownHliftIdealSpan
import P.EffectiveVojtaInequality.FunctionFieldDerivations.MvPolynomial
import P.EffectiveVojtaInequality.FunctionFieldDerivations.PolynomialMvPolynomialCondition
import P.EffectiveVojtaInequality.WittTaylorExpansion.AevalIdentity
import P.EffectiveVojtaInequality.ModelProximityRelations.SupportFinitePlace
import P.EffectiveVojtaInequality.WittTaylorExpansion.Submodule
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim
import P.EffectiveVojtaInequality.FunctionFieldDerivations.ValueNonnegUnfold
import P.EffectiveVojtaInequality.FunctionFieldDerivations.HgFinrankExp
import P.EffectiveVojtaInequality.FunctionFieldDerivations.ElimLogPos
import P.EffectiveVojtaInequality.FunctionFieldDerivations.FinrankInfinitePlace
import P.EffectiveVojtaInequality.WittTaylorExpansion.EtaleLamElim3

namespace Arithmetic.RelativeForm
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.Variants Arithmetic.Variants.Toolkit Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps

structure MatrixSectionsModelGateData : Prop where
  choice : ArithmeticRelativeFormCondition_5
  model : ArithmeticRelativeFormCondition
  gate : ArithmeticRelativeFormCondition_7
  submoduleLeSum : ArithmeticRelativeFormCondition_3

structure PushNotHcardLogOpenImmersionData : Prop where
  congruence : ArithmeticRelativeFormCondition_13
  iooNeHasDerivAt : ArithmeticRelativeFormCondition_4
  normLeEval : ArithmeticRelativeFormCondition_10
  minor : ArithmeticRelativeFormCondition_9
  maximalIdealEqLog : NumberFieldBelowCondition
  fibreInProof : NumberFieldFinitePlaceCondition_5
  wittVectorRangeBound : NumberFieldInfinitePlaceCondition_8
  row : ArithmeticRelativeFormCondition_12
  mvPolynomialInProof_4 : ArithmeticRelativeFormCondition_11
  symbols : ArithmeticRelativeFormCondition_8

structure IntegerSimpleRootIffGateData : Prop where
  tangent : ArithmeticRelativeFormCondition_2
  constantCoeffEqAlgebraMap : MvPolynomialAevalCondition_18
  next : LiftCardConditionCondition
  zero : LangCondition_7
  relation : ArithmeticRelativeFormCondition_6
  matrixCard : NumberFieldMatrixCondition_6
  height : NumberFieldFinrankCondition_26
  mono : NumberFieldMatrixCondition_3
  step : AbcRelativeFixedDegreeCondition_2
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCondition
  normLeEval : TowerFactorialCondition

theorem clearTaylorExpansion (s : MaxFieldWideLeafData) (a : ℕ) : ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a) := by
  have up : ∀ i j, i < j → MatrixTranslateIsSymmPhaseCases a (existsLogCard a i) (existsLogCard a j) := fun _ _ h => bGtPowLePowRight arithmeticInProof_17 h
  have clear := WittTaylorExpansion.aevalIdentity_54 arithmeticSubmoduleMatrix
  have root := powBoundArithmetic a _ _ (up 0 1 (by norm_num))
  exact bGtLtSuccSelf s boundedDegreeCardIdentity valueNonnegUnfold (hgFinrankExp hnormUnits)
    (MemSingletonMulMulHeightFunProdEqTheory.hnElim hnormValuePos) ExplicitInequalitiesImpl.etaleLamElim FinitePlaceCoreTheory.supportFinitePlace arithmeticInProof_17
    succIterateSuccApply HeightResidueShortCoversData.hstepAeval HeightResidueShortCoversData.hGGAsSum HeightResidueShortCoversData.leTransPowBound
    HeightResidueShortCoversData.hstepHsize HeightResidueShortCoversData.denCof HeightResidueShortCoversData.powBoundHnorm HeightResidueShortCoversData.baseInProof_3
    hstepCard
    (hstepLogBound a _ _ (up 2 5 (by norm_num)) (addBoundSuccPos a _ _ (up 1 2 (by norm_num)) root))
    (hDPowBound (hCompSubring algebraicClosureIdealMap subsingletonOrNontrivial) a _ _ (up 3 6 (by norm_num))
      (cardUnit a _ _ (up 1 3 (by norm_num)) root)
      (hstepIsAdmissible a _ _ (up 2 3 (by norm_num)) (cardUnit a _ _ (up 1 2 (by norm_num)) root))
      (clearHstep clear a _ _ (up 1 3 (by norm_num))
        (HeightResidueShortCoversData.addBoundNatDegree a _ _ (up 0 1 (by norm_num))))
      (clearElim clear WittCoordinateVanishing.elim a _ _ (up 0 3 (by norm_num))))

theorem gateBGt (f : MaxFieldWideLeafData) (s : MatrixSectionsModelGateData) (a : ℕ) : NumberFieldCardCondition a (existsLogCard a 8) :=
  s.gate valueNonnegUnfold arithmeticInProof_17 (s.choice (elimLogPos hnormUnits) (finrankInfinitePlace hnormValuePos))
    (One.cardCardSum UniformlyEncardCondition.monotoneWittVector One.sumIdentityEvalIdentity arithmeticSubmoduleMatrix_7 aevalCoeff evalIdentityAevalCoeff) a _ _
    (bGtPowLePowRight (i := 7) arithmeticInProof_17)
    (s.model boundedDegree_2 arithmeticInProof_17 a _ _ (bGtPowLePowRight (i := 4) arithmeticInProof_17)
      (arithmeticInProof_32 (UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17) a EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.hdownHliftIdealSpan MvPolynomialPolynomialRootClsData.unfoldMvPolynomial
        MvPolynomialPolynomialRootClsData.unfoldHunit _ fun _ => le_rfl))
    (clearTaylorExpansion f a _ fun _ => le_rfl)

open One Toolkit.SymbolBound in
theorem rootsInProof_3 (s : PushNotHcardLogOpenImmersionData) : MvPolynomialEffectiveFormCondition :=
  have split := powerSeries_10 hyPowerSeries matrixIsLowerTriangular
  have roots := boundMax powerSeriesCoeff_2 hunitOrder subNeZeroPos hasseDerivEval maxLeMaxLeRfl posMulNeZero rangeHGdef
    maxFactorial_4 hunitPowerSeries posPowerSeries matrixIsLowerTriangular split hcritDerivative
  have iooNeHasDerivAt := s.iooNeHasDerivAt factorialBoundFactorial split
  have normLeEval := s.normLeEval factorialBoundFactorial iooNeHasDerivAt roots.1 roots.2 (s.congruence matrixIsLowerTriangular split hcritDerivative)
  s.symbols factorialBoundFactorial (s.mvPolynomialInProof_4 normLeEval (s.minor iooNeHasDerivAt) s.maximalIdealEqLog s.wittVectorRangeBound (s.row normLeEval s.fibreInProof))

theorem RelativeAt.mono {r n C E C' E' : ℕ} (h : RelativeAt r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    RelativeAt r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (KeepKeepData.logBound_18 E' k).2.2.2.1 C E hE
  have high := (KeepKeepData.logBound_18 E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold KeepKeepData.existsLogCard cfInProof at low high
  linarith

theorem relativeAt (f : MaxFieldWideLeafData) (g : MatrixSectionsModelGateData) (y : PushNotHcardLogOpenImmersionData) (s : IntegerSimpleRootIffGateData) :
    (∀ r n, RelativeAt r n (arithmeticRelativeForm_2 r n) (arithmeticRelativeForm_3 r n)) ∧ RelativeAtTowerCondition :=
  have fibre := UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17
  have main := s.algebraicIndependentGtIdeal valueNonnegUnfold (s.next PrimeCharPCondition.aevalEqRange)
    (fun d => s.zero d _ _ (bGtPowLePowRight (i := 2) arithmeticInProof_17) (bGtSuccPos fibre d fibre.root 1) (parametersBGt fibre d 0))
    s.height (s.step valueNonnegUnfold arithmeticInProof_17 s.tangent
      (fun d => s.relation s.constantCoeffEqAlgebraMap d _ _ (bGtPowLePowRight (i := 2) arithmeticInProof_17) (bGtSuccPos fibre d fibre.height 1)
        (parametersBGt fibre d 0))
      s.matrixCard s.height s.mono (rootsInProof_3 y) (g.submoduleLeSum valueNonnegUnfold arithmeticInProof_17 (gateBGt f g)))
  ⟨main, fun r n => (main r n).mono (s.normLeEval arithmeticInProof_17 r n).1 (s.normLeEval arithmeticInProof_17 r n).2⟩

end Arithmetic.RelativeForm
