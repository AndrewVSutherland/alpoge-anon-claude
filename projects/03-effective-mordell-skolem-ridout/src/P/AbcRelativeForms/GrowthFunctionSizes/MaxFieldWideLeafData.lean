import P.AbcRelativeForms.TaylorHenselLifting.IsAdmissible
import P.FixedDegreeWittMethod.BlowupSubstitution.Shift
import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition

namespace Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations

def CardConditionArithmeticCondition : Prop := RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (AbcPolynomialMethod.towerConstantsSize AbcPolynomialMethod.arithmeticInProof_7) → BlockSizeCardCondition blockSize →
  IntermediateFieldSubmoduleMatrixData CardCondition_18
def TaylorExpansionCondition : Prop := WittTaylorExpansion.PrimeCharPCondition_8 → WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PrimeCharPCondition_28 a G'

def existsLogCard (a i : ℕ) : ℕ → ℕ := (arithmeticInProof a)^[9 ^ i]

variable {a i j : ℕ}

theorem stepEqTop_2 (bGt : MonotoneConditionCondition) {G : ℕ → ℕ} (h : ∀ b, existsLogCard a (i + 1) b ≤ G b) : MatrixTranslateIsSymmPhaseCases a (existsLogCard a i) G :=
  ((bGt a).2.2 _ (bGt a).1).2.2.2 i G h

theorem bGtPowLePowRight (bGt : MonotoneConditionCondition) (h : i < j := by norm_num) : MatrixTranslateIsSymmPhaseCases a (existsLogCard a i) (existsLogCard a j) :=
  stepEqTop_2 bGt fun b => ((bGt a).2.2 _ (bGt a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure MaxFieldWideLeafData : Prop where
  bGt : MonotoneConditionCondition
  rankLePow : ArithmeticCondition_16
  cardMembership : HeightResidueShortCoversData
  maxInProof_9 : CardConditionArithmeticCondition
  wide : ExplicitInequalitiesEffectiveForm_2
  filterInProof_2 : ExplicitInequalitiesEffectiveForm_3
  trueGt : EffectiveFormExplicitInequalities
  mvPolynomialDistinct : ExplicitInequalitiesEffectiveForm
  root : ArithmeticCondition_26
  trace : ArithmeticCondition_31
  descendsImpl : ArithmeticCondition_29
  cover : ExplicitInequalitiesEffectiveForm_4
  arithmeticEffectiveForm_2 : TaylorExpansionCondition
  valueIdentity : WittVectorCondition
  vanishing : ModelPrimeCondition_2
  components : ModelIsAdmissibleCondition
  one : WittVectorCondition_5
  norm : WittVectorCondition_3
  taylor : WittVectorCondition_4
  family : WittVectorCondition_6
  leafInProof_4 : IntermediateFieldSubmoduleMatrixData ModelPrimeCondition
  formula : WittVectorCondition_2

theorem bGtLtSuccSelf (s : MaxFieldWideLeafData)
    (maxInProof_9 : RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (AbcPolynomialMethod.towerConstantsSize AbcPolynomialMethod.arithmeticInProof_7)) (pass : BlockSizeCardCondition blockSize)
    (clear : WittTaylorExpansion.PrimeCharPCondition_8) (elim : WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData) (lifts : IdealMvPolynomialCondition_9) (sizes : FinitePlaceCoreTheory.NumberFieldInfinitePlaceCondition_4) (a : ℕ) :
    ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a) := by
  have up : ∀ i j, i < j → MatrixTranslateIsSymmPhaseCases a (existsLogCard a i) (existsLogCard a j) := fun _ _ h => bGtPowLePowRight s.bGt h
  have leaf : ∀ {P}, IntermediateFieldSubmoduleMatrixData P → ∀ j, P (existsLogCard a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have matrixEqFinitePlace : ∀ b Q, existsLogCard a 2 (b + Q) ≤ (Q + 2) ^ existsLogCard a 2 b := fun b Q => by
    have := s.rankLePow a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.maxInProof_9 maxInProof_9 pass) 0)
  have st := s.filterInProof_2 a _ _ (up 2 3 (by norm_num)) matrixEqFinitePlace wi (leaf s.cardMembership.algebra 1) (leaf s.cardMembership.short 1)
    (leaf s.cardMembership.formallySmoothIsLocalRing 1)
  have measureInProof_2 := s.trueGt a _ _ (up 3 4 (by norm_num)) (leaf s.cardMembership.numBoundInProof 2) (leaf s.cardMembership.formallySmoothIsLocalRing 2) st
  have aevalMemSubmodule := s.mvPolynomialDistinct a _ _ (up 4 5 (by norm_num)) measureInProof_2 (leaf s.cardMembership.merge 3) (leaf s.cardMembership.matrixCard 3)
    (leaf s.cardMembership.input 3) (leaf s.cardMembership.formallySmoothIsLocalRing 3) (leaf s.cardMembership.height 3)
  have toPArithmeticAction := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.descendsImpl a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) toPArithmeticAction)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.cardMembership.weights 4) (leaf s.cardMembership.base 4) de aevalMemSubmodule
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.valueIdentity a _ _ (up 1 3 (by norm_num)) toPArithmeticAction)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.valueIdentity a _ _ (up 1 2 (by norm_num)) toPArithmeticAction))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.cardMembership.wittVector_9 0))
    (s.arithmeticEffectiveForm_2 clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (stepEqTop_2 s.bGt h) fa (leaf s.leafInProof_4 5) pr

theorem wittVectorLinear (initial : PrimeShiftCondition) (linear : PrimeCharPCondition_4) (polyInProof_3 : FromBlocksDetCondition)
    (wittVector_9 : ArithmeticCondition_51) (gateInProof : ArithmeticCondition_28) (evalIdentity_25 : ValuationConditionFilterCondition) (order : ArithmeticCondition_59)
    (chartImpl : ArithmeticCondition_61) (tensor : ArithmeticCondition_52) : PrimeCharPCondition_9 ∧ PrimeCharPCondition_7 :=
  ⟨gateInProof (wittVector_9 linear),
    tensor (evalIdentity_25 linear initial) (order linear initial (wittVector_9 linear)) polyInProof_3 (chartImpl linear initial)⟩

end Arithmetic.V.GrowthSteps
