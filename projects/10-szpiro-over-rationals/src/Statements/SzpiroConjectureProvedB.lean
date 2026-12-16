import Statements.SzpiroConjecture
import P.SzpiroConjecture.ExplicitConstants.SzpiroOverRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroConjectureProofB.szpiroConjectureEqRoot_2 : @SzpiroConjecture.AbcStatement.tower = @_root_.AbcStatement.tower := rfl

theorem SzpiroConjectureProofB.definitions_agree :
    @SzpiroConjecture.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.Corollaries.ConductorCount.HasCoefficientOrders ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.Corollaries.ConductorCount.HasCuspAtOrigin ∧
    @SzpiroConjecture.Corollaries.ConductorCount.cubicDisc = @_root_.Corollaries.ConductorCount.cubicDisc ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasStarOrders = @_root_.Corollaries.ConductorCount.HasStarOrders ∧
    @SzpiroConjecture.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.Corollaries.ConductorCount.SatisfiesStarCondition ∧
    @SzpiroConjecture.Corollaries.ConductorCount.IsModelOf = @_root_.Corollaries.ConductorCount.IsModelOf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroConjectureProofB.szpiroConjectureEqRoot_3 : @SzpiroConjecture.Corollaries.IsGloballyMinimal = @_root_.Corollaries.IsGloballyMinimal := rfl

theorem SzpiroConjectureProofB.szpiroConjectureEqRoot_4 : @SzpiroConjecture.Corollaries.sizeRoot = @_root_.Corollaries.sizeRoot := rfl

theorem SzpiroConjectureProofB.szpiroConjectureEqRoot_6 : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.Arithmetic.ExplicitConstantsForm.integerConstant := by
  funext n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant _root_.Arithmetic.ExplicitConstantsForm.integerConstant
  rw [SzpiroConjectureProofB.szpiroConjectureEqRoot_2]

theorem SzpiroConjectureProofB.szpiroConjectureEqRoot_5 : @SzpiroConjecture.Corollaries.ConductorCount.oggValues = @_root_.Corollaries.ConductorCount.oggValues := by
  funext p _ E
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem SzpiroConjectureProofB.szpiroConjectureEqRoot : @SzpiroConjecture.Corollaries.ConductorCount.conductorExponent = @_root_.Corollaries.ConductorCount.conductorExponent := by
  funext p _ E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent _root_.Corollaries.ConductorCount.conductorExponent
  rw [SzpiroConjectureProofB.szpiroConjectureEqRoot_5]

theorem SzpiroConjectureProofB.szpiroConjectureEqRoot_7 : @SzpiroConjecture.Corollaries.ConductorCount.conductor = @_root_.Corollaries.ConductorCount.conductor := by
  funext E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor _root_.Corollaries.ConductorCount.conductor
  first
    | (rw [SzpiroConjectureProofB.szpiroConjectureEqRoot]; done)
    | (rw [SzpiroConjectureProofB.szpiroConjectureEqRoot]; rfl)

theorem SzpiroConjectureProofB.statement_eq_proof_type : SzpiroConjecture.OverRationals =
    (type_of% fun n W hΔ hW B hB => (@Arithmetic.SubTranscendentalCondition.IntermediateFieldAdjoinCondition_5.szpiroConjectureSharpOverRationals n W hΔ hW B hB).1) := by
  unfold SzpiroConjecture.OverRationals
  first
    | (rw [SzpiroConjectureProofB.szpiroConjectureEqRoot_7, SzpiroConjectureProofB.szpiroConjectureEqRoot_6, SzpiroConjectureProofB.szpiroConjectureEqRoot_4, SzpiroConjectureProofB.szpiroConjectureEqRoot_3]; done)
    | (rw [SzpiroConjectureProofB.szpiroConjectureEqRoot_7, SzpiroConjectureProofB.szpiroConjectureEqRoot_6, SzpiroConjectureProofB.szpiroConjectureEqRoot_4, SzpiroConjectureProofB.szpiroConjectureEqRoot_3]; rfl)

theorem SzpiroConjectureProofB.theoremProved : SzpiroConjecture.OverRationals :=
  SzpiroConjectureProofB.statement_eq_proof_type.mpr fun n W hΔ hW B hB => (@Arithmetic.SubTranscendentalCondition.IntermediateFieldAdjoinCondition_5.szpiroConjectureSharpOverRationals n W hΔ hW B hB).1
