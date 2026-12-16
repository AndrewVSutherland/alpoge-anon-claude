module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Real UpperHalfPlane Corollaries
open scoped Classical

namespace PrimeZModCondition_43

lemma termEqExp (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      exp (-(2 * π * τ.im / (48 * p)) * (m : ℝ) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * π * Complex.I * τ * m ^ 2 / (48 * p) =
      ((2 * π * (m : ℝ) ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul]
  simp [UpperHalfPlane.coe_im]
  ring

lemma expGt_10 {β : ℝ} (hβ : 0 < β) :
    Summable fun m : ℤ => exp (-β * (m : ℝ) ^ 2) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := β / π) (div_pos hβ pi_pos) 0
  refine h.congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1
  field_simp

end PrimeZModCondition_43

open PrimeZModCondition_43 in
theorem outPrime_36 : PrimeZModCondition_43 := by
  intro p _ c τ
  set β : ℝ := 2 * π * τ.im / (48 * p) with hAddIdentity_9
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hβ : 0 < β := by
    rw [hAddIdentity_9]; exact div_pos (by have := τ.im_pos; positivity) (by positivity)
  set g : ℤ → ℝ := fun m => exp (-β * (m : ℝ) ^ 2) with hg
  have hgs : Summable g := expGt_10 hβ
  set F : ZMod p → ℤ → ℝ := fun x m =>
    if (m : ZMod 48) = c ∧ (m : ZMod p) = x then g m else 0 with hF
  have hFs : ∀ x, Summable (F x) := fun x =>
    Summable.of_nonneg_of_le (fun m => by simp only [hF]; split_ifs <;> positivity)
      (fun m => by simp only [hF]; split_ifs <;> simp [hg, (exp_pos _).le]) hgs
  have step1Impl : ∀ x : ZMod p, ‖zModExp_2 c τ x‖ ≤ ∑' m, F x m := by
    intro x
    unfold zModExp_2
    have hn : (fun m : ℤ => ‖if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
        Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖) = F x := by
      funext m; simp only [hF, hg, hAddIdentity_9]; split_ifs <;> simp [termEqExp]
    rw [← hn]
    exact norm_tsum_le_tsum_norm (hn ▸ hFs x)
  have step2Impl : ∑ x : ZMod p, ∑' m, F x m = ∑' m : ℤ, if (m : ZMod 48) = c then g m else 0 := by
    rw [← Summable.tsum_finsetSum (fun x _ => hFs x)]
    congr 1; funext m
    simp only [hF]
    split_ifs with h
    · simp [h]
    · simp [h]
  have step3 : (∑' m : ℤ, if (m : ZMod 48) = c then g m else 0) = expInProof_41 c β := by
    unfold expInProof_41
    have hinj : Function.Injective fun k : ℤ => (c.val : ℤ) + 48 * k := by
      intro a b h; simpa using h
    rw [← hinj.tsum_eq]
    · congr 1; funext k
      have : (((c.val : ℤ) + 48 * k : ℤ) : ZMod 48) = c := by
        push_cast
        rw [show (48 : ZMod 48) = 0 by decide, zero_mul, add_zero, ZMod.natCast_zmod_val]
      simp only [this, ite_true, hg]; push_cast; ring_nf
    · intro m hm
      have hmcImpl : (m : ZMod 48) = c := by
        by_contra h; exact hm (by simp [h])
      have hd : ((48 : ℕ) : ℤ) ∣ m - c.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmcImpl, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨k, hk⟩ := hd
      exact ⟨k, by simp only; omega⟩
  calc ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ≤ ∑ x : ZMod p, ∑' m, F x m :=
        Finset.sum_le_sum fun x _ => step1Impl x
    _ = expInProof_41 c β := by rw [step2Impl, step3]

end Arithmetic.Variants.ModularFormHeights
