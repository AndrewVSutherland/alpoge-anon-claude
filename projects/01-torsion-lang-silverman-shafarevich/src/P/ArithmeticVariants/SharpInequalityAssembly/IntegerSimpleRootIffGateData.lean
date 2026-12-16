import P.AbcRelativeForms.GrowthFunctionSizes.MaxFieldWideLeafData
import P.ArithmeticVariants.GrowthSteps.Regular
import P.ArithmeticVariants.SharpInequalityAssembly.TowerConditionCondition

namespace Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveForm

structure BGtHeightRootFramesData : Prop where
  bGt : MonotoneConditionCondition
  height : IntermediateFieldSubmoduleMatrixData NumberFieldQuotOfSizeCondition
  root : IntermediateFieldSubmoduleMatrixData LangImpl.NumberFieldPolynomialCondition
  kernel : IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_10
  inverse : IntermediateFieldSubmoduleMatrixData PolynomialMvPolynomialCondition_3
  parameters : LangCondition_4
  factor : LangCondition_5
  generator : ArithmeticCondition_10
  model : ArithmeticCondition_21

structure LinearRelationZerosFramesData : Prop where
  linear : PolynomialElimination.InfiniteIsDomainCondition
  relation : PolynomialElimination.PrimeCharPCondition_16
  zeros : PolynomialElimination.LiftConditionHeightTransferCondition
  rank : PolynomialElimination.LiftConditionHeightTransferCondition_2
  small : PolynomialElimination.LiftCondition_19
  transfer : PolynomialElimination.HeightTransferCondition
  degree : DenCondition_3
  witness : DenCondition_2
  explicitConstantsForm : HeightTransferCondition_50
  traces : NumberFieldCardCondition_21
  fderivIdentity_2 : HeightTransferCondition_2
  fields : HeightTransferCondition_4

structure IntegerSimpleRootIffGateData : Prop where
  tangent : IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_9
  next : CutOutInWeightLangCondition
  framesInProof_3 : LangRelativeFormCondition
  liftCondition_34 : VariantsCondition
  mvPolynomialInProof_4 : TowerConditionCondition
  submoduleLeSum : NumberFieldMvPolynomialCondition_61
  addLtCard : SizeDepthCondition_2
  frames : TowerConditionCondition_2
  algebraMapIff : TowerConditionCondition_5

variable (s : BGtHeightRootFramesData) (a : ℕ)
include s

theorem bGtSuccPos {P : (ℕ → ℕ) → Prop} (h : IntermediateFieldSubmoduleMatrixData P) (j : ℕ) : P (existsLogCard a (j + 1)) :=
  h a _ _ (bGtPowLePowRight s.bGt j.succ_pos)

theorem parametersBGt (j : ℕ) : CharZeroMvPolynomialCondition_4 a (existsLogCard a (j + 2)) :=
  s.parameters a _ _ (bGtPowLePowRight (i := 1) s.bGt (by omega)) (bGtSuccPos s a s.kernel 0)

theorem generatorBGt : IsHomogeneousGenCondition_2 a (existsLogCard a 3) :=
  s.generator a _ _ (bGtPowLePowRight (i := 2) s.bGt) (bGtSuccPos s a s.height 1) (parametersBGt s a 0)
    (s.factor a _ _ (bGtPowLePowRight (i := 1) s.bGt) (bGtSuccPos s a s.root 0) (bGtSuccPos s a s.height 0))

theorem arithmeticInProof_32 (lift : EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.CharZeroPointCondition) (free : MvPolynomialPolynomialRootClsData.CharZeroIntermediateFieldCondition_8)
    (covers : MvPolynomialPolynomialRootClsData.MvPolynomialPolynomialCondition) : ChainLiftValidData (existsLogCard a 4) (NumberFieldMvPolynomialCondition_7 a) := fun _ h =>
  s.model lift free covers a _ _ (stepEqTop_2 s.bGt h) (bGtSuccPos s a s.height 2) (parametersBGt s a 1)
    (generatorBGt s a) (bGtSuccPos s a s.inverse 2)

theorem powGt_62 (t : LinearRelationZerosFramesData) (lift : EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.CharZeroPointCondition) (minpoly : SizeCalculus.MvPolynomialAlgebraicIndependent_2)
    (place : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_14) (mulIdentity_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) :
    NumberFieldCardCondition_3 a (existsLogCard a 9) fun g => 2 ^ existsLogCard a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have explicitConstantsForm := t.explicitConstantsForm a _ _ (bGtPowLePowRight (i := 0) (j := 4) s.bGt)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (bGtPowLePowRight (i := 4) s.bGt)
    (t.fderivIdentity_2 lift a _ _ (bGtPowLePowRight (i := 3) s.bGt) (bGtSuccPos s a s.height 2) (parametersBGt s a 1)
      (generatorBGt s a) (bGtSuccPos s a s.inverse 2))
    (t.witness place mulIdentity_31 ext a _ _ (bGtPowLePowRight (i := 1) s.bGt)
      (t.degree t.linear minpoly a _ _ (bGtPowLePowRight (i := 0) s.bGt))) explicitConstantsForm.1 explicitConstantsForm.2

theorem framesBGt (u : IntegerSimpleRootIffGateData) (cut : PrimeCharPCondition.CutOutInWeightImpl) (idealNeZero : UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.FinitePlacePrimesCondition)
    (rankOne : UltrafilterLogDerivatives.mvPolynomialMatrix.AbsoluteValueMatrixCondition_2) (le : CharZeroCondition.NumberFieldInfinitePlaceCondition_2) (gate : ∀ a, NumberFieldCardCondition a (existsLogCard a 9))
    (normal : ∀ a, NumberFieldCardCondition_3 a (existsLogCard a 9) fun g => 2 ^ existsLogCard a 9 g) : TowerCondition_6 ∧ TowerCondition_8 :=
  have frames := u.frames s.bGt le s.height u.tangent (u.mvPolynomialInProof_4 idealNeZero rankOne) u.submoduleLeSum u.addLtCard fun a =>
    u.liftCondition_34 a (existsLogCard a 9) (bGtPowLePowRight (j := 10) s.bGt).1 (normal a) (gate a)
      (u.next cut a _ _ (bGtPowLePowRight (i := 0) s.bGt))
      (u.framesInProof_3 a _ _ (bGtPowLePowRight (i := 2) s.bGt) (bGtSuccPos s a s.root 1) (parametersBGt s a 0))
  ⟨frames, u.algebraMapIff frames⟩

end Arithmetic.V.GrowthSteps
