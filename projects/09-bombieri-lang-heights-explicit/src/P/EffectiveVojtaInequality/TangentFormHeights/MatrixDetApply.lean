import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated

namespace AbsoluteValueMatrixCondition_11

theorem sumLeCard_4 {F ι : Type} [Field F] (v : AbsoluteValue F ℝ) (hvImpl : IsNonarchimedean v) (s : Finset ι)
    (f : ι → F) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hvImpl _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem equivEqOne {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    v ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end AbsoluteValueMatrixCondition_11

open AbsoluteValueMatrixCondition_11 in
theorem matrixDetApply_5 : AbsoluteValueMatrixCondition_11 := by
  intro F _ v m M x hvImpl hx hM
  rw [Matrix.det_apply']
  refine sumLeCard_4 v hvImpl _ _ _ (pow_nonneg (zero_le_one.trans hx) m) fun σ _ => ?_
  rw [map_mul, equivEqOne, one_mul, map_prod]
  calc ∏ i, v (M (σ i) i) ≤ ∏ _i : Fin m, x := by
        gcongr with i
        exact hM _ _
    _ = x ^ m := by simp

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
