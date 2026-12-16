import P.ArithmeticVariants.SharpInequalityAssembly.IntegerSimpleRootIffGateData
import P.ArithmeticVariants.SharpInequalityAssembly.DualConditionCondition
import P.ArithmeticVariants.SharpInequalityAssembly.IntegerSimpleRootIffGateData2

namespace Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds

theorem factorialBound_2 (bGt : MonotoneConditionCondition) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : existsLogCard a i b ≤ existsLogCard a j b :=
  ((bGt a).2.2 _ (bGt a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem oneGateBGt (s : One.MatrixSectionsModelGateData) (span : UniformlyEncardCondition.PrimeCharPCondition_2) (bounded : MvPolynomialBoundedDegreeCondition) (bGt : MonotoneConditionCondition)
    (aux : PrimeCharPCondition_24) (gateInProof : PrimeCharPCondition_9) (tensor : PrimeCharPCondition_7)
    (point : ∀ a, ChainLiftValidData (existsLogCard a 4) (NumberFieldMvPolynomialCondition_7 a)) (formula : ∀ a, ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : NumberFieldCardCondition a (existsLogCard a i) :=
  One.gateBGt s span bounded bGt aux gateInProof tensor (point a _ (factorialBound_2 bGt a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (factorialBound_2 bGt a hi)

structure MaxQuotMonotoneConditionGradientData : Prop where
  maximalIdealEqLog : IntermediateFieldSubmoduleMatrixData SystemLeadCondition_4
  maxInProof_9 : IntermediateFieldSubmoduleMatrixData PairMvPolynomialCondition_3
  quot : MonotoneCondition_6
  gradient : MonotoneMonotoneConditionCondition
  formsImpl : MonotoneConditionCondition_9
  hypersurfaceImpl : MonotoneConditionCondition_14
  point : ArithmeticCondition_160
  normLeEval : MonotoneConditionCondition_8
  field : MonotoneConditionTowerCondition
  dual : MonotoneConditionTowerCondition_2
  impArithmeticGt : DualConditionCondition_13

theorem logHeightLeAdd_2 (s : BGtHeightRootFramesData) (t : MaxQuotMonotoneConditionGradientData) (zeros : PolynomialElimination.InfiniteMvPolynomialCondition) (dual : DualCondition_2)
    (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (sum : PairForm.NumberFieldFinitePlaceCondition_3) (count : PairForm.PairNumberFieldCondition)
    (frames : TowerCondition_6) : TowerAlgebraicIndependentCondition ∧ MvPolynomialIsHomogeneousCondition_81 :=
  ⟨t.impArithmeticGt dual ext _ _ (t.dual s.bGt sum count t.maxInProof_9 s.kernel s.parameters t.point t.normLeEval t.field t.quot frames),
    t.hypersurfaceImpl s.bGt t.maximalIdealEqLog t.quot t.gradient (t.formsImpl zeros) frames⟩

end Arithmetic.V.GrowthSteps
