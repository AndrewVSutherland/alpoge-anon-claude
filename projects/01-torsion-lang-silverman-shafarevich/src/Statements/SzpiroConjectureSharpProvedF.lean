import Statements.SzpiroConjectureSharp
import P.SzpiroConjecture.SzpiroFromAbc.SzpiroConjectureSharpOverField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SzpiroConjectureSharpProofF.definitions_agree :
    @SzpiroConjectureSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @SzpiroConjectureSharp.Corollaries.DivAt = @_root_.Corollaries.DivAt ∧
    @SzpiroConjectureSharp.Corollaries.IntegralAt = @_root_.Corollaries.IntegralAt ∧
    @SzpiroConjectureSharp.Corollaries.IsModelAt = @_root_.Corollaries.IsModelAt ∧
    @SzpiroConjectureSharp.Corollaries.minDiscOrd = @_root_.Corollaries.minDiscOrd ∧
    @SzpiroConjectureSharp.Corollaries.condExp = @_root_.Corollaries.condExp ∧
    @SzpiroConjectureSharp.Corollaries.logMinDisc = @_root_.Corollaries.logMinDisc ∧
    @SzpiroConjectureSharp.Corollaries.logTameCond = @_root_.Corollaries.logTameCond ∧
    @SzpiroConjectureSharp.Corollaries.jInv = @_root_.Corollaries.jInv ∧
    @SzpiroConjectureSharp.Corollaries.naiveCurveHeight = @_root_.Corollaries.naiveCurveHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_6 : @SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith = @_root_.Corollaries.SzpiroFieldSharpWith := rfl

theorem SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_9 : @SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith = @_root_.Corollaries.JInvariantHeightFieldSharpWith := rfl

theorem SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_3 : @SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith = @_root_.Corollaries.GeneralisedSzpiroFieldSharpWith := rfl

theorem SzpiroConjectureSharpProofF.statement_eq_proof_type : SzpiroConjectureSharp.OverField = (type_of% @Arithmetic.AddAssocFactorialTheory.szpiroConjectureSharpOverField) := by
  unfold SzpiroConjectureSharp.OverField
  first
    | (rw [SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_6, SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_9, SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_3]; done)
    | (rw [SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_6, SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_9, SzpiroConjectureSharpProofF.szpiroConjectureSharpEqRoot_3]; rfl)

theorem SzpiroConjectureSharpProofF.theoremProved : SzpiroConjectureSharp.OverField :=
  SzpiroConjectureSharpProofF.statement_eq_proof_type.mpr @Arithmetic.AddAssocFactorialTheory.szpiroConjectureSharpOverField
