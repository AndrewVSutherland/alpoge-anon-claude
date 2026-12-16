module
public import P.EffectiveHeightBounds.LinearRecurrences.NumberFieldPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open ComplexConjugate

private def arithmeticRoth_107 {n : ℕ} (c y : Fin n → ℂ) (w : ℂ) : ℂ :=
  ∑ s, if y s = w then c s else 0

private theorem valueEqZero_1040 (W : Finset ℂ) :
    ∀ a : ℂ → ℂ, (∀ m : ℕ, ∑ w ∈ W, a w * w ^ m = 0) → ∀ w ∈ W, a w = 0 := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert w₀ S hw₀ ih =>
    intro a ha
    have hb : ∀ w ∈ S, a w * (w - w₀) = 0 := by
      refine ih (fun w => a w * (w - w₀)) (fun m => ?_)
      have h1 := ha (m + 1)
      have h0 := ha m
      rw [Finset.sum_insert hw₀] at h1 h0
      have hsplit : ∑ w ∈ S, a w * (w - w₀) * w ^ m =
          ∑ w ∈ S, a w * w ^ (m + 1) - w₀ * ∑ w ∈ S, a w * w ^ m := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [hsplit]
      linear_combination h1 - w₀ * h0
    have hS : ∀ w ∈ S, a w = 0 := fun w hw =>
      (mul_eq_zero.mp (hb w hw)).resolve_right (sub_ne_zero.mpr fun h => hw₀ (h ▸ hw))
    have h0 := ha 0
    rw [Finset.sum_insert hw₀, Finset.sum_eq_zero fun w hw => by rw [hS w hw, zero_mul]] at h0
    simp only [pow_zero, mul_one, add_zero] at h0
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact h0
    · exact hS w hw

private theorem sumIdentity_783 {n : ℕ} (c y : Fin n → ℂ) (W : Finset ℂ)
    (hW : ∀ s, y s ∈ W) (m : ℕ) :
    ∑ s, c s * y s ^ m = ∑ w ∈ W, arithmeticRoth_107 c y w * w ^ m := by
  classical
  unfold arithmeticRoth_107
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  simp [hW s]

private theorem unfoldSumCongrGt_2 {n : ℕ} (P : ℂ → Prop) [DecidablePred P] (c y : Fin n → ℂ)
    (w : ℂ) :
    arithmeticRoth_107 (fun s => if P (y s) then c s else 0) y w = if P w then arithmeticRoth_107 c y w else 0 := by
  unfold arithmeticRoth_107
  split_ifs with hw
  · exact Finset.sum_congr rfl fun s _ => by by_cases h : y s = w <;> simp [h, hw]
  · exact Finset.sum_eq_zero fun s _ => by by_cases h : y s = w <;> simp [h, hw]

theorem univImage_16 : InjectiveUnivFilterCondition := by
  classical
  intro n e z _ hRealEqTrue R m
  set W : Finset ℂ := Finset.univ.image z ∪ Finset.univ.image (fun s => conj (z s))
  have hzWImpl : ∀ s, z s ∈ W := fun s =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hcWImpl : ∀ s, conj (z s) ∈ W := fun s =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun s => conj (z s)) (Finset.mem_univ s))
  have hconj : ∀ k : ℕ, ∑ s, conj (e s) * conj (z s) ^ k = arithmeticRoth_38 e z k := by
    intro k
    rw [← Complex.conj_eq_iff_im.mpr (hRealEqTrue k)]
    simp only [arithmeticRoth_38, map_sum, map_mul, map_pow]
  have hAB : ∀ w ∈ W,
      arithmeticRoth_107 e z w = arithmeticRoth_107 (fun s => conj (e s)) (fun s => conj (z s)) w := by
    have h := valueEqZero_1040 W
      (fun w => arithmeticRoth_107 e z w - arithmeticRoth_107 (fun s => conj (e s)) (fun s => conj (z s)) w)
      (fun k => by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← sumIdentity_783 _ _ W hzWImpl, ← sumIdentity_783 _ _ W hcWImpl, hconj,
          arithmeticRoth_38, sub_self])
    exact fun w hw => sub_eq_zero.mp (h w hw)
  have hL : univFilter_7 e z R m =
      ∑ w ∈ W, (if ‖w‖ = R then arithmeticRoth_107 e z w else 0) * w ^ m := by
    rw [univFilter_7, Finset.sum_filter]
    rw [show (∑ s, if ‖z s‖ = R then e s * z s ^ m else 0) =
        ∑ s, (if ‖z s‖ = R then e s else 0) * z s ^ m from
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp]
    rw [sumIdentity_783 _ _ W hzWImpl]
    exact Finset.sum_congr rfl fun w _ => by rw [unfoldSumCongrGt_2 (fun w => ‖w‖ = R)]
  have hR : conj (univFilter_7 e z R m) = ∑ w ∈ W,
      (if ‖w‖ = R then arithmeticRoth_107 (fun s => conj (e s)) (fun s => conj (z s)) w else 0) *
        w ^ m := by
    rw [univFilter_7, Finset.sum_filter, map_sum]
    rw [show (∑ s, conj (if ‖z s‖ = R then e s * z s ^ m else 0)) =
        ∑ s, (if ‖conj (z s)‖ = R then conj (e s) else 0) * conj (z s) ^ m from
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp_all]
    rw [sumIdentity_783 _ _ W hcWImpl]
    exact Finset.sum_congr rfl fun w _ => by rw [unfoldSumCongrGt_2 (fun w => ‖w‖ = R)]
  rw [← Complex.conj_eq_iff_im, hR, hL]
  exact Finset.sum_congr rfl fun w hw => by rw [hAB w hw]

end Arithmetic.Roth.Subspace
