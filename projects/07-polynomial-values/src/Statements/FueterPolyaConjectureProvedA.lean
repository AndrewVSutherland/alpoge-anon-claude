import Statements.FueterPolyaConjecture
import P.DiophantineApplications.SectorPacking.FueterPolyaAndPolynomialValues

theorem FueterPolyaConjectureProofA.definitions_agree :
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.BinaryPolynomial = @_root_.Arithmetic.Deduction.BinaryValues.BinaryPolynomial ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.Arithmetic.Deduction.BinaryValues.ev ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.Arithmetic.Deduction.BinaryValues.val ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat = @_root_.Arithmetic.Deduction.BinaryValues.NotOntoNat ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique = @_root_.Arithmetic.Deduction.BinaryValues.PairingUnique ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing = @_root_.Arithmetic.Deduction.BinaryValues.NoIntPairing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FueterPolyaConjectureProofA.statement_eq_proof_type :
    FueterPolyaConjecture.IntegerStatement = ((type_of% @Arithmetic.Deduction.BinaryValues.pairingUnique) ∧
      (type_of% @Arithmetic.Deduction.BinaryValues.notOntoNat) ∧
      (type_of% @Arithmetic.Deduction.BinaryValues.noIntPairing)) :=
  rfl

theorem FueterPolyaConjectureProofA.theoremProved : FueterPolyaConjecture.IntegerStatement :=
  ⟨@Arithmetic.Deduction.BinaryValues.pairingUnique,
    @Arithmetic.Deduction.BinaryValues.notOntoNat,
    @Arithmetic.Deduction.BinaryValues.noIntPairing⟩
