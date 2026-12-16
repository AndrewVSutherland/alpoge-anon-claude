module
public import P.EffectiveHeightBounds.FormHeights.HaveIInfiniteNorm

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem logBound_570 (T : Finset (FinitePlace K)) (v : FinitePlace K) :
    Real.log (idealAbsNorm (insert v T)) ≤
      Real.log (idealAbsNorm T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have hN : ∀ v' : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v'.maximalIdeal.asIdeal : ℝ) := fun v' =>
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v'.maximalIdeal.ne_bot))
  have hpos : 0 < idealAbsNorm T := Finset.prod_pos fun v' _ => one_pos.trans_le (hN v')
  by_cases hvImpl : v ∈ T
  · rw [Finset.insert_eq_of_mem hvImpl]
    linarith [Real.log_nonneg (hN v)]
  · unfold idealAbsNorm at hpos ⊢
    rw [Finset.prod_insert hvImpl, Real.log_mul (one_pos.trans_le (hN v)).ne' hpos.ne']
    linarith

open Classical in
theorem haveIFiniteNorm : NumberFieldFinitePlaceCondition_34 := by
  intro K _ _ m hm y hy hu T hT v
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, v (y l) = finiteNorm v y := exists_eq_ciSup_of_finite
  have hT' : ∀ v' : FinitePlace K, (∃ l l', v' (y l) ≠ v' (y l')) → v' ∈ insert v T :=
    fun v' h => Finset.mem_insert_of_mem (hT v' h)
  refine ⟨fun _ => (0 : Fin (m + 1)).succAbove,
    fun v' => (if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove,
    ⟨fun _ => linearIndependentGt_9 m 0,
      fun _ _ => linearIndependentGt_9 m _⟩, ?_, logBound_570 T v⟩
  have hinf : ∀ w : InfinitePlace K, ∑ i : Fin m,
      (w.mult : ℝ) * Real.log (infiniteNorm w y / w (succInProof m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j)) := by
    intro w
    simp only [Fin.succAbove_zero_apply, succIdentity_14]
  have hfin : ∀ v' : FinitePlace K, ∑ i : Fin m, Real.log (finiteNorm v' y /
      v' (succInProof m ((if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finiteNorm v' y / v' (y j)) +
        if v' = v then Real.log (finiteNorm v y / v (∑ l, y l)) else 0 := by
    intro v'
    have h := succAboveEqSucc
      (fun r => Real.log (finiteNorm v' y / v' (succInProof m r ⬝ᵥ y))) (if v' = v then l₀.succ else 0)
    rw [h]
    simp only [succIdentity_14, sumIdentity_314]
    by_cases hvImpl : v' = v
    · rw [if_pos hvImpl, if_pos hvImpl, hvImpl, succIdentity_14, ← hl₀,
        div_self ((FinitePlace.pos_iff (w := v)).mpr (hy l₀)).ne', Real.log_one, sub_zero]
    · rw [if_neg hvImpl, if_neg hvImpl, sumIdentity_314, sub_self]
  have key := infinitePlaceEqLog_2 y hy (insert v T) hT' hm0
  unfold infinitePlaceMult_4 affineHeight
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self v T), ← add_assoc, key]
  apply le_of_eq
  ring

end Arithmetic.Roth.Subspace
