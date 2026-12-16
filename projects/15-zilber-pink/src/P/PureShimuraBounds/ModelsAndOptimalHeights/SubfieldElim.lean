import P.PureShimuraBounds.ModelsAndOptimalHeights.RootElimCondition

set_option autoImplicit false
namespace UseIterateAddApplyTheory
open PureShimuraBounds PureShimuraBounds.J PureShimuraBoundsProof
theorem subfieldElim (h : DedekindZetaIsArithFrobAtTheory.KeepCondition) {P : Prop} (k : ∀ F, ContainsSpecialLinearAckMinpolyData F → CanonicalModels.ModelSpecCondition_3 F → P) : P :=
  have o : AllData := ⟨h⟩
  (existsExplicitInequalitiesSubfield (subfieldInProof_47 o)).elim fun S n => use 14 fun F e g l => k (casesZero^[900] F)
    ⟨⟨submoduleCompletionSubring.at g l 900, containsSpecialLinearAck e 900⟩, subfieldInProof_47 o, (frameGt_9 o).at g l 900, (frameGt_11 o S n).at g l 900, (frameGt_4 o S n).at g l 900⟩
    ((frameGt_18 o).at g l 900)
end UseIterateAddApplyTheory
