module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition2
import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section

namespace Arithmetic.CompleteVarieties
open NumberField

namespace ArithmeticCondition_148
variable {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}

private def arithmeticAbelianHeights_6 (𝒜 : V.Atlas q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.Point F) (w : Place F) (i : Fin (q + 1)) : ℝ :=
  (insert 1 (Finset.univ.image fun j => w.norm (P.value (𝒜.t i j)))).max'
    (Finset.insert_nonempty _ _)

private theorem normBoundInProof_170 (𝒜 : V.Atlas q s) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.Point F) (w : Place F) (i : Fin (q + 1)) (j : Fin s) :
    w.norm (P.value (𝒜.t i j)) ≤ arithmeticAbelianHeights_6 𝒜 P w i := by
  unfold arithmeticAbelianHeights_6
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)

private theorem sizeLeTower_2 (𝒜 : V.Atlas q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.Point F) (w : Place F) (i : Fin (q + 1)) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ j, w.norm (P.value (𝒜.t i j)) ≤ B) : arithmeticAbelianHeights_6 𝒜 P w i ≤ B := by
  unfold arithmeticAbelianHeights_6
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hB
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h j

private theorem exists_isMaxOrderIndexSet (𝒜 : V.Atlas q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.Point F) (w : Place F) : ∃ i, 𝒜.IsMaxOrderIndexSet P w i := by
  classical
  obtain ⟨i₀, hi₀⟩ := 𝒜.covers P.pt
  obtain ⟨i, hi, hminImpl⟩ := (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1).exists_min_image
    (arithmeticAbelianHeights_6 𝒜 P w) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB h j => ?_⟩
  exact (normBoundInProof_170 𝒜 P w i j).trans
    ((hminImpl i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)).trans (sizeLeTower_2 𝒜 P w i' hB h))

end ArithmeticCondition_148

open ArithmeticCondition_148 in
theorem emptyElim_3 : ArithmeticCondition_148 := by
  intro hAtlasIdentity finrankInProof_25 k _ _ V D
  obtain ⟨q, s, 𝒜, -, hf⟩ := hAtlasIdentity k V Unit fun _ => D
  choose f hf using hf ()
  refine ⟨fun F _ _ _ P w => -Real.log (w.norm (P.value (f (exists_isMaxOrderIndexSet 𝒜 P w).choose))),
    ?_⟩
  exact finrankInProof_25 k V q s 𝒜 D f _ hf fun F _ _ _ P w =>
    ⟨_, (exists_isMaxOrderIndexSet 𝒜 P w).choose_spec, rfl⟩

end Arithmetic.CompleteVarieties
