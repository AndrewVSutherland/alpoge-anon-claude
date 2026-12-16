import P.AbcPolynomialMethod.TangentProximityBounds.BGtHeightRootFramesData
import P.AbcPolynomialMethod.TangentProximityBounds.ArithmeticCondition
import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
import P.AbcPolynomialMethod.TangentProximityBounds.PairArithmeticCondition
import P.AbcPolynomialMethod.AbcStatements.Tower
import P.AbcPolynomialMethod.FinalStage.IntegerSimpleRootIffGateData

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm

theorem factorialBound_2 (bGt : MonotoneConditionCondition) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : existsLogCard a i b ≤
    existsLogCard a j b :=
  ((bGt a).2.2 _ (bGt a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem oneGateBGt (s : NumberFieldAbc.FinalStage.MatrixSectionsModelGateData) (span : elimIdentity_128.PrimeCharPCondition_57)
    (bounded : MvPolynomialBoundedDegreeCondition) (bGt : MonotoneConditionCondition)
    (aux : PrimeCharPCondition_24) (gateInProof : PrimeCharPCondition_9) (tensor : PrimeCharPCondition_7)
    (point : ∀ a, ChainLiftValidData (existsLogCard a 4) (NumberFieldMvPolynomialCondition_7 a))
    (formula : ∀ a, ChainLiftValidData (existsLogCard a 7) (ModelIsAdmissibleCondition_2 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : NumberFieldCardCondition a (existsLogCard a i) :=
  NumberFieldAbc.FinalStage.gateBGt s span bounded bGt aux gateInProof tensor
      (point a _ (factorialBound_2 bGt a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (factorialBound_2 bGt a hi)

end ExplicitBounds.NumberFieldAbc.GrowthSteps
