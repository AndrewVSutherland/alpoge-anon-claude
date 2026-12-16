module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open Module

theorem aevalNeZero_2 {K : Type} [Field K] {n g : ℕ} (w : Fin g → Fin n → K)
    (hw : Submodule.span K (Set.range w) = ⊤) :
    ∃ I : Fin n → Fin g, (Matrix.of fun i => w (I i)).det ≠ 0 := by
  classical
  obtain ⟨b, hbw, hspanImpl, hli⟩ := exists_linearIndependent K (Set.range w)
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → Fin n → K)) := by
    rw [Subtype.range_coe, hspanImpl, hw]
  let e : b ≃ Fin n := (Basis.mk hli hspImpl).indexEquiv (Pi.basisFun K (Fin n))
  have hmem : ∀ i : Fin n, ∃ j, w j = (e.symm i : Fin n → K) := fun i => hbw (e.symm i).2
  refine ⟨fun i => (hmem i).choose, ?_⟩
  have mulLeAdd : (Matrix.of fun i => w ((hmem i).choose)).row = fun i => (e.symm i : Fin n → K) :=
    funext fun i => (hmem i).choose_spec
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp (by
    rw [mulLeAdd]; exact hli.comp _ e.symm.injective)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit).ne_zero

end Corollaries.GeneratedCotangent
