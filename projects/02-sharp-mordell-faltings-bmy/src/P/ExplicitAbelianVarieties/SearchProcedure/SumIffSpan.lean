import P.ExplicitAbelianVarieties.SearchProcedure.ValueEqZero

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Submodule Module

variable {R F α α' β : Type} [CommRing R] [DecidableEq R] [Field F] [Fintype α] [Fintype α']
    [Fintype β] {φ : R →+* F}
  (h : Function.Injective φ) {A : α → β → R} {A' : α' → β → R}
include h

theorem rangeCardEqFinrank (A : α → β → R) :
    rangeCard A = finrank F (span F (Set.range fun a => φ ∘ A a)) := by
  classical
  exact (rangeCardIdentity h A).symm.trans (rangeCardEqFinrank_2 _)

theorem rangeCardIffSpan : (rangeCard (Sum.elim A A') = rangeCard A ∧ rangeCard A = rangeCard A') ↔
    span F (Set.range fun a => φ ∘ A a) = span F (Set.range fun a => φ ∘ A' a) := by
  have e : (Set.range fun a => φ ∘ Sum.elim A A' a) =
      (Set.range fun a => φ ∘ A a) ∪ Set.range fun a => φ ∘ A' a := Sum.range_eq _
  simp only [rangeCardEqFinrank h]
  rw [e, span_union]
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun k => by rw [k, sup_idem]; exact ⟨rfl, rfl⟩⟩
  exact (eq_of_le_of_finrank_eq le_sup_left h₁.symm).trans
    (eq_of_le_of_finrank_eq le_sup_right (h₁.trans h₂).symm).symm

theorem sumIffSpan :
    ((∀ a a', ∑ b, A a b * A' a' b = 0) ∧ rangeCard A + rangeCard A' = Fintype.card β) ↔
    ∀ v : β → F, (∀ a', ∑ b, v b * φ (A' a' b) = 0) ↔ v ∈ span F (Set.range fun a => φ ∘ A a) := by
  classical
  let N : Matrix α' β F := Matrix.of fun a' b => φ (A' a' b)
  have mem : ∀ v, v ∈ LinearMap.ker N.mulVecLin ↔ ∀ a', ∑ b, v b * φ (A' a' b) = 0 := fun v => by
    simp [N, funext_iff, Matrix.mulVec, dotProduct, mul_comm]
  have null : rangeCard A' + finrank F (LinearMap.ker N.mulVecLin) = Fintype.card β := by
    rw [rangeCardEqFinrank h, ← Module.finrank_fintype_fun_eq_card F,
      ← N.mulVecLin.finrank_range_add_finrank_ker]
    exact congrArg (· + _) N.rank_eq_finrank_span_row.symm
  have le : (∀ a a', ∑ b, A a b * A' a' b = 0) ↔
      span F (Set.range fun a => φ ∘ A a) ≤ LinearMap.ker N.mulVecLin := by
    simp only [span_le, Set.range_subset_iff, SetLike.mem_coe, mem, Function.comp_apply, ← map_mul,
      ← map_sum,
      map_eq_zero_iff φ h]
  simp only [← mem]
  rw [le, rangeCardEqFinrank h A, ← SetLike.ext_iff]
  exact ⟨fun k => (eq_of_le_of_finrank_eq k.1 (by omega)).symm, fun k => ⟨k.ge, by rw [← k]; omega⟩⟩

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
