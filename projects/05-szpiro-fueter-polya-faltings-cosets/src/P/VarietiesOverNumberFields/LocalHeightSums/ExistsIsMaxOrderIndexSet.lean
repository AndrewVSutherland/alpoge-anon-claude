module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

theorem exists_isMaxOrderIndexSet {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (hP : ∃ i, P.pt ∈ (𝒜.U i).1) (w : Place F) :
    ∃ i, 𝒜.IsMaxOrderIndexSet P w i := by
  classical
  obtain ⟨i, hi, hminImpl⟩ := Finset.exists_min_image (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1)
    (fun i => Finset.univ.fold max 1 fun j => w.norm (P.value (𝒜.t i j)))
    (by obtain ⟨i, h⟩ := hP; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB hb j => ?_⟩
  have h1 : w.norm (P.value (𝒜.t i j)) ≤ Finset.univ.fold max 1 fun j => w.norm (P.value (𝒜.t i j)) :=
    (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h2 := hminImpl i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
  have h3 : (Finset.univ.fold max 1 fun j => w.norm (P.value (𝒜.t i' j))) ≤ B :=
    (Finset.fold_max_le _).2 ⟨hB, fun j _ => hb j⟩
  linarith

end Arithmetic.CompleteVarieties.ArithmeticCondition_9
