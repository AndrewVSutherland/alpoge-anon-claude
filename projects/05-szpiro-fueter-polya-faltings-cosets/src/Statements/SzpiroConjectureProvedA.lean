import Statements.SzpiroConjecture
import P.SzpiroConjecture.ExplicitConstants.SzpiroAndJHeightOverField
import P.SzpiroConjecture.ExplicitConstants.SzpiroConjectureConstantComputable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem szpiroConjectureAbcStatement.szpiroConjectureEqRoot_2 : @SzpiroConjecture.AbcStatement.tower = @_root_.AbcStatement.tower := rfl

theorem szpiroConjectureAbcStatement.definitions_agree :
    @SzpiroConjecture.Corollaries.DivAt = @_root_.Corollaries.DivAt ∧
    @SzpiroConjecture.Corollaries.IntegralAt = @_root_.Corollaries.IntegralAt ∧
    @SzpiroConjecture.Corollaries.IsModelAt = @_root_.Corollaries.IsModelAt ∧
    @SzpiroConjecture.Corollaries.minDiscOrd = @_root_.Corollaries.minDiscOrd ∧
    @SzpiroConjecture.Corollaries.condExp = @_root_.Corollaries.condExp ∧
    @SzpiroConjecture.Corollaries.logMinDisc = @_root_.Corollaries.logMinDisc ∧
    @SzpiroConjecture.Corollaries.logTameCond = @_root_.Corollaries.logTameCond ∧
    @SzpiroConjecture.Corollaries.szpiroIndex = @_root_.Corollaries.szpiroIndex ∧
    @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.Corollaries.szpiroFieldSharpConst :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem szpiroConjectureAbcStatement.szpiroConjectureEqRoot_8 : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant = @_root_.Arithmetic.ExplicitConstantsForm.sharpConstant := by
  funext d n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant _root_.Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [szpiroConjectureAbcStatement.szpiroConjectureEqRoot_2]

theorem szpiroConjectureAbcStatement.evalIdentity_11 : @SzpiroConjecture.Corollaries.SzpiroFieldSharpWith = @_root_.Corollaries.SzpiroFieldSharpWith := rfl

theorem szpiroConjectureAbcStatement.algebraMapIdentity_26 : @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.Corollaries.szpiroFieldSharpConst := rfl

theorem szpiroConjectureAbcStatement.statement_eq_proof_type :
    SzpiroConjecture.OverField = (type_of% (@Arithmetic.AckermannBounds.AbcCorollaries.szpiroAndJHeightOverField).1) ∧
    SzpiroConjecture.ConstantComputable = (type_of% @Arithmetic.AckermannBounds.NatAddToCompTheory.szpiroConjectureConstantComputable) := by
  unfold SzpiroConjecture.OverField SzpiroConjecture.ConstantComputable
  rw [szpiroConjectureAbcStatement.szpiroConjectureEqRoot_8, szpiroConjectureAbcStatement.evalIdentity_11, szpiroConjectureAbcStatement.algebraMapIdentity_26]
  exact ⟨rfl, rfl⟩

theorem szpiroConjectureAbcStatement.theoremProved : SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable :=
  ⟨szpiroConjectureAbcStatement.statement_eq_proof_type.1.mpr (@Arithmetic.AckermannBounds.AbcCorollaries.szpiroAndJHeightOverField).1,
    szpiroConjectureAbcStatement.statement_eq_proof_type.2.mpr @Arithmetic.AckermannBounds.NatAddToCompTheory.szpiroConjectureConstantComputable⟩
