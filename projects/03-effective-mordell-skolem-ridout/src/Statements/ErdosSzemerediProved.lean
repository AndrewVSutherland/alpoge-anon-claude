import Statements.ErdosSzemeredi
import P.EffectiveVojtaInequality.SumProductEstimates.ErdosSzemeredi

set_option smartUnfolding false in
theorem ErdosSzemerediProof.definitions_agree :
    @ErdosSzemeredi.Corollaries.SumProduct.sums = @_root_.Corollaries.SumProduct.sums ∧
    @ErdosSzemeredi.Corollaries.SumProduct.prods = @_root_.Corollaries.SumProduct.prods ∧
    @ErdosSzemeredi.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith = @_root_.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets = @_root_.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith = @_root_.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms = @_root_.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem ErdosSzemerediProof.statement_eq_proof_type : ErdosSzemeredi.Statement = 
    ((type_of% @Corollaries.SumProduct.ExplicitConstantsForm.threeSets) ∧ (type_of% @Corollaries.SumProduct.ExplicitConstantsForm.manyTerms)) :=
  rfl

theorem ErdosSzemerediProof.theoremProved : ErdosSzemeredi.Statement :=
  ErdosSzemerediProof.statement_eq_proof_type.mpr ⟨Corollaries.SumProduct.ExplicitConstantsForm.threeSets, Corollaries.SumProduct.ExplicitConstantsForm.manyTerms⟩
