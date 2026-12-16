import Statements.FueterPolyaExplicit
import P.EffectiveHeightBounds.FormHeights.InjectiveFrom

theorem FueterPolyaExplicitProof.definitions_agree :
    @FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom = @_root_.Arithmetic.Deduction.RationalValues.InjectiveFrom :=
  rfl

theorem FueterPolyaExplicitProof.statement_eq_proof_type : FueterPolyaExplicit.Statement = (type_of% @Arithmetic.Deduction.RationalValues.fueterPolyaExplicit) :=
  congrFun FueterPolyaExplicitProof.definitions_agree 421

theorem FueterPolyaExplicitProof.theoremProved : FueterPolyaExplicit.Statement :=
  FueterPolyaExplicitProof.statement_eq_proof_type.mpr Arithmetic.Deduction.RationalValues.fueterPolyaExplicit
