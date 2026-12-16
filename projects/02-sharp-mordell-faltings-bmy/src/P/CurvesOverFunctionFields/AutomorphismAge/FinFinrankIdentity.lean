import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem finFinrankIdentity : IsCMConditionCardConditionCondition_4 := by
  intro hE L V V' _ _ _ _ _ e ζ T T' W f h hf
  have := h.fin
  have finrankIdentity_2 : ∀ U ≤ W, finrank L U = finrank L ↥(U ⊓ LinearMap.ker f) + finrank L (U.map f) := fun U hU => by
    have := Submodule.finiteDimensional_of_le hU
    rw [← (f.domRestrict U).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, add_comm]
  have finrankEqSubmodule : ∀ (k : ℕ), ∀ v ∈ W, (T' ^ k) (f v) = f ((T ^ k) v) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      exact fun v hvImpl => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← hf v hvImpl, ih _ (h.map v hvImpl)]
  have r1 : SubmoduleFinrankBoundCondition e ζ T (W ⊓ LinearMap.ker f) := ⟨h.pos, h.prim, inferInstance, fun v hvImpl => ⟨h.map v hvImpl.1,
    (hf v hvImpl.1).trans ((congrArg T' hvImpl.2).trans (map_zero _))⟩, fun v hvImpl => h.pow v hvImpl.1⟩
  have r2 : SubmoduleFinrankBoundCondition e ζ T' (W.map f) := ⟨h.pos, h.prim, inferInstance,
    by rintro _ ⟨v, hvImpl, rfl⟩; exact ⟨_, h.map v hvImpl, hf v hvImpl⟩, by rintro _ ⟨v, hvImpl, rfl⟩; rw [finrankEqSubmodule e v hvImpl, h.pow v hvImpl]⟩
  have eq := (sum_eq_sum_iff_of_le (s := range e) (f := finInf ζ T W)
    (g := fun j => finInf ζ T (W ⊓ LinearMap.ker f) j + finInf ζ T' (W.map f) j) fun j _ => by
      rw [finInf, finrankIdentity_2 _ inf_le_left, inf_right_comm]
      refine Nat.add_le_add_left (Submodule.finrank_mono ?_) _
      rintro _ ⟨v, hvImpl, rfl⟩
      exact ⟨⟨v, hvImpl.1, rfl⟩, End.mem_eigenspace_iff.2 (by rw [← hf v hvImpl.1, End.mem_eigenspace_iff.1 hvImpl.2, map_smul])⟩).1
    (by rw [sum_add_distrib, (hE L V e ζ T _ h).1, (hE L V e ζ T _ r1).1, (hE L V' e ζ T' _ r2).1, finrankIdentity_2 W le_rfl])
  refine ⟨r1, r2, fun j => ?_⟩
  have := eq _ (mem_range.2 (Nat.mod_lt j h.pos))
  unfold finInf at this ⊢
  rwa [pow_eq_pow_mod j h.prim.pow_eq_one]

end Arithmetic.FunctionFieldCurves.AutomorphismAge
