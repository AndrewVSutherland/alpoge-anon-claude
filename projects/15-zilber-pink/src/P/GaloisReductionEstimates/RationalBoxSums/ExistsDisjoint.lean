module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem existsDisjoint_2 {σ : Type} [DecidableEq σ] (s : Finset σ) (E : σ → Finset MixedAlphabetIndex) (V : Finset MixedAlphabetIndex) :
    ∃ (g : σ → mixedRenamingGroup) (J : σ → Finset MixedAlphabetIndex), (∀ i ∈ s, EquivPermCondition (g i) (E i) (J i) ∧ Disjoint (J i) (E i ∪ V)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, J, hgJ, hJImpl⟩ := ih
    obtain ⟨g', J', hJ', hex⟩ := existsDisjoint (E a) (V ∪ s.biUnion J)
    refine ⟨Function.update g a g', Function.update J a J', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hex, Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp hJ').1,
          (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).1⟩⟩
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hia]
        exact hgJ i hi
    · have key : ∀ j ∈ s, Disjoint J' (J j) := fun j hj =>
        ((Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).2).mono_right
          (Finset.subset_biUnion_of_mem J hj)
      intro i hi j hj hij
      by_cases hia : i = a <;> by_cases hjaImpl : j = a
      · exact absurd (hia.trans hjaImpl.symm) hij
      · subst hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hjaImpl
        simp only [Function.update_self, Function.update_of_ne hjaImpl]
        exact key j hj'
      · subst hjaImpl
        have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        simp only [Function.update_self, Function.update_of_ne hia]
        exact (key i hi').symm
      · have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hjaImpl
        simp only [Function.update_of_ne hia, Function.update_of_ne hjaImpl]
        exact hJImpl i hi' j hj' hij

end ZeroFreeHalfPlane
