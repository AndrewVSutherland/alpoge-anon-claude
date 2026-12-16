import P.AbcPolynomialMethod.FinalStage.ArithmeticRelativeFormCondition
import P.AbcPolynomialMethod.FinalStage.Regular
import P.AbcPolynomialMethod.Specialization.MaxFieldWideLeafData

namespace ExplicitBounds.NumberFieldAbc.FinalStage
open Arithmetic Arithmetic.V NumberFieldAbc.GrowthSteps Arithmetic.V.EffectiveForm

structure MatrixSectionsModelGateData : Prop where
  aEqEmpty : AbsoluteValueMatrixCondition
  matrixInProof_75 : MatrixLeadCondition_2
  choice : ArithmeticRelativeFormCondition_5
  sections : EtaleCoordinatesCondition_6
  model : ArithmeticRelativeFormCondition
  gate : ArithmeticRelativeFormCondition_7

theorem gateBGt (s : MatrixSectionsModelGateData) (span : elimIdentity_128.PrimeCharPCondition_57) (bounded : MvPolynomialBoundedDegreeCondition)
    (bGt : MonotoneConditionCondition)
    (aux : PrimeCharPCondition_24) (gateInProof : PrimeCharPCondition_9) (tensor : PrimeCharPCondition_7) {a : ℕ}
    (point : NumberFieldMvPolynomialCondition_7 a (existsLogCard a 6)) (formula : ModelIsAdmissibleCondition_2 a (existsLogCard a 7)) :
        ChainLiftValidData (existsLogCard a 8) (NumberFieldCardCondition a) :=
  fun _ h => s.gate bGt (s.choice s.aEqEmpty s.matrixInProof_75)
      (s.sections span s.matrixInProof_75 aux gateInProof tensor) a _ _
    (stepEqTop_2 bGt h) (s.model bounded bGt a _ _ (stepEqTop_2 bGt fun _ => le_rfl) point) formula

structure IntegerSimpleRootIffGateData : Prop where
  integer : SubmoduleMatrixCoreCondition
  submoduleLeSum : ArithmeticRelativeFormCondition_3
  simple : EqnDerivativeCondition
  rootIff : PolynomialPowerSeriesCondition
  relation : PolynomialMvPolynomialCondition_13
  height : NumberFieldMvPolynomialCondition_43
  mono : NumberFieldMatrixCondition_3
  iooNeHasDerivAt : ArithmeticRelativeFormCondition_6
  matrixCard : NumberFieldMatrixCondition_6
  step : LiftCondition
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCondition
  bound : AbcStatementTowerCondition_4

theorem computableCurves (s : IntegerSimpleRootIffGateData) (bGt : MonotoneConditionCondition) (gate : ∀ a, NumberFieldCardCondition a (existsLogCard a 8))
    (symbols : MvPolynomialEffectiveFormCondition)
    (hD : SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2 SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2.arithmeticSubmoduleMatrix_3) (hZImpl : SharpInequalityReduction.NumberFieldFinrankCondition_28
        SharpInequalityReduction.arithmeticSubmoduleMatrix_4) (hM : SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_4) :
    (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)) ∧ AbcStatement.SharpInequalityAtTowerCondition :=
  have main := s.algebraicIndependentGtIdeal hD hZImpl hM (s.step s.simple
    (s.iooNeHasDerivAt s.rootIff s.relation) s.matrixCard s.height s.mono symbols (s.submoduleLeSum bGt s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans
      (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end ExplicitBounds.NumberFieldAbc.FinalStage
