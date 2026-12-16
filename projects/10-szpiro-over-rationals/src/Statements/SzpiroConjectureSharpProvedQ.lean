import Statements.SzpiroConjectureSharp
import P.SzpiroConjecture.ExplicitConstants.SzpiroOverRationals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_2 : @SzpiroConjectureSharp.AbcStatement.tower = @_root_.AbcStatement.tower := rfl

theorem SzpiroConjectureSharpProofQ.definitions_agree :
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.Corollaries.ConductorCount.HasCoefficientOrders ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.Corollaries.ConductorCount.HasCuspAtOrigin ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.cubicDisc = @_root_.Corollaries.ConductorCount.cubicDisc ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasStarOrders = @_root_.Corollaries.ConductorCount.HasStarOrders ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.Corollaries.ConductorCount.SatisfiesStarCondition ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf = @_root_.Corollaries.ConductorCount.IsModelOf :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot : @SzpiroConjectureSharp.Corollaries.twoCubic = @_root_.Corollaries.twoCubic := rfl

theorem SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_5 : @SzpiroConjectureSharp.Corollaries.curveArea = @_root_.Corollaries.curveArea := rfl

theorem SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_2 : @SzpiroConjectureSharp.Corollaries.faltingsHeightInt = @_root_.Corollaries.faltingsHeightInt := rfl

theorem SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_8 : @SzpiroConjectureSharp.Corollaries.nonsingularPoints = @_root_.Corollaries.nonsingularPoints := rfl

theorem SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_7 : @SzpiroConjectureSharp.Corollaries.localIndex = @_root_.Corollaries.localIndex := rfl

theorem SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_4 : @SzpiroConjectureSharp.Corollaries.tamagawaProduct = @_root_.Corollaries.tamagawaProduct := rfl

theorem SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_3 : @SzpiroConjectureSharp.Corollaries.IsGloballyMinimal = @_root_.Corollaries.IsGloballyMinimal := rfl

theorem SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_4 : @SzpiroConjectureSharp.Corollaries.sizeRoot = @_root_.Corollaries.sizeRoot := rfl

theorem SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_6 : @SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.Arithmetic.ExplicitConstantsForm.integerConstant := by
  funext n
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant _root_.Arithmetic.ExplicitConstantsForm.integerConstant
  rw [SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_2]

theorem SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_5 : @SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues = @_root_.Corollaries.ConductorCount.oggValues := by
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
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent = @_root_.Corollaries.ConductorCount.conductorExponent := by
  funext p _ E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent _root_.Corollaries.ConductorCount.conductorExponent
  rw [SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_5]

theorem SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_7 : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductor = @_root_.Corollaries.ConductorCount.conductor := by
  funext E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor _root_.Corollaries.ConductorCount.conductor
  first
    | (rw [SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot]; done)
    | (rw [SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot]; rfl)

theorem SzpiroConjectureSharpProofQ.statement_eq_proof_type : SzpiroConjectureSharp.OverRationals =
    (type_of% @Arithmetic.SubTranscendentalCondition.IntermediateFieldAdjoinCondition_5.szpiroConjectureSharpOverRationals) := by
  unfold SzpiroConjectureSharp.OverRationals
  first
    | (rw [SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_7, SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_6, SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_4, SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_3,
        SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_2, SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_4]; done)
    | (rw [SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_7, SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_6, SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_4, SzpiroConjectureSharpProofQ.szpiroConjectureEqRoot_3,
        SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_2, SzpiroConjectureSharpProofQ.szpiroConjectureSharpEqRoot_4]; rfl)

theorem SzpiroConjectureSharpProofQ.theoremProved : SzpiroConjectureSharp.OverRationals :=
  SzpiroConjectureSharpProofQ.statement_eq_proof_type.mpr @Arithmetic.SubTranscendentalCondition.IntermediateFieldAdjoinCondition_5.szpiroConjectureSharpOverRationals
