import P.AbcPolynomialMethod.Specialization.MaxFieldWideLeafData
import P.AbcPolynomialMethod.FinalStage.Height
import P.AbcPolynomialMethod.TangentProximityBounds.ArithmeticCondition
import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
import P.AbcPolynomialMethod.TangentProximityBounds.PairArithmeticCondition
import P.AbcPolynomialMethod.AbcStatements.Tower

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm

structure BGtHeightRootFramesData : Prop where
  bGt : MonotoneConditionCondition
  height : IntermediateFieldSubmoduleMatrixData Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition
  root : IntermediateFieldSubmoduleMatrixData Arithmetic.V.EffectiveForm.LangImpl.NumberFieldPolynomialCondition
  kernel : IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_10
  inverse : IntermediateFieldSubmoduleMatrixData PolynomialMvPolynomialCondition_3
  parameters : LangCondition_4
  factor : LangCondition_5
  generator : ArithmeticCondition_10
  model : ArithmeticCondition_21

variable (s : BGtHeightRootFramesData) (a : ℕ)
include s

theorem bGtSuccPos {P : (ℕ → ℕ) → Prop} (h : IntermediateFieldSubmoduleMatrixData P) (j : ℕ) : P (existsLogCard a (j + 1)) :=
  h a _ _ (bGtPowLePowRight s.bGt j.succ_pos)

theorem parametersBGt (j : ℕ) : CharZeroMvPolynomialCondition_4 a (existsLogCard a (j + 2)) :=
  s.parameters a _ _ (bGtPowLePowRight (i := 1) s.bGt (by omega)) (bGtSuccPos s a s.kernel 0)

theorem generatorBGt : IsHomogeneousGenCondition_2 a (existsLogCard a 3) :=
  s.generator a _ _ (bGtPowLePowRight (i := 2) s.bGt) (bGtSuccPos s a s.height 1)
      (parametersBGt s a 0)
    (s.factor a _ _ (bGtPowLePowRight (i := 1) s.bGt) (bGtSuccPos s a s.root 0)
        (bGtSuccPos s a s.height 0))

theorem arithmeticInProof_32 (lift : JacobianCriterionHeights.TopologicalSpaceENNRealCondition.CharZeroPointCondition)
    (free : ExplicitBounds.MvPolynomialPolynomialRootClsData.CharZeroIntermediateFieldCondition_8)
    (covers : ExplicitBounds.MvPolynomialPolynomialRootClsData.MvPolynomialPolynomialCondition) : ChainLiftValidData (existsLogCard a 4) (NumberFieldMvPolynomialCondition_7 a) := fun _ h =>
  s.model lift free covers a _ _ (stepEqTop_2 s.bGt h) (bGtSuccPos s a s.height 2)
      (parametersBGt s a 1)
    (generatorBGt s a) (bGtSuccPos s a s.inverse 2)

end ExplicitBounds.NumberFieldAbc.GrowthSteps
