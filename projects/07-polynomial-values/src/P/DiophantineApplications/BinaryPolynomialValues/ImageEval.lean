module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues

open Polynomial

namespace MemRootsSubCExistsNotMemFinsetTheory

theorem sNotMem_2 (S : Finset ℚ) : ∃ n : ℕ, (n : ℚ) ∉ S := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (S.preimage ((↑) : ℕ → ℚ) Nat.cast_injective.injOn)
  exact ⟨n, fun h => hn (Finset.mem_preimage.mpr h)⟩

end MemRootsSubCExistsNotMemFinsetTheory

open MemRootsSubCExistsNotMemFinsetTheory in
theorem imageEval : EvalCondition_3 := by
  intro L
  obtain ⟨x, hx⟩ := sNotMem_2 (L.image fun l => l.1.eval 0)
  obtain ⟨y, hy⟩ := sNotMem_2
    (L.biUnion fun l => (l.1 - C (x : ℚ)).roots.toFinset.image fun r => l.2.eval r)
  refine ⟨x, y, fun l hl r h => hy ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hNeInProof : l.1 ≠ C (x : ℚ) := fun hc =>
    hx (Finset.mem_image.mpr ⟨l, hl, by rw [hc, eval_C]⟩)
  refine Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨r, ?_, h₂⟩⟩
  exact Multiset.mem_toFinset.mpr (mem_roots_sub_C'.mpr ⟨hNeInProof, h₁⟩)

end Arithmetic.Deduction.BinaryValues
