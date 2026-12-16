module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.SubMove

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset
set_option linter.unusedSectionVars false

section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma AddCommMonoidCondition.subringLinearMap {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : AddCommMonoidCondition P r F :=
  ⟨t ∘ (Fintype.equivFinOfCardEq hr).symm, fun _ => h _,
    hF.trans (Equiv.sum_comp _ t).symm⟩
lemma AddCommMonoidCondition.add {r s F G} (h : AddCommMonoidCondition P r F) (h' : AddCommMonoidCondition P s G) : AddCommMonoidCondition P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := h'
  exact AddCommMonoidCondition.subringLinearMap (Sum.elim t u) (Sum.rec ht hu) (by simp)
    (Fintype.sum_sum_type (Sum.elim t u)).symm
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ}

end MulUnusedSectionVarsTheory
