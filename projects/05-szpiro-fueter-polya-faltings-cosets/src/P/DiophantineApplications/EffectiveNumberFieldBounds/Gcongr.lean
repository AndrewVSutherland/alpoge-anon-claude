module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial AbcStatement

variable {F : Type} [Field F] [NumberField F]

private theorem coeffLeH {Q : F[X]} {B : ℝ} (hB : 0 ≤ B) (hQ : ∀ k, ht (Q.coeff k) ≤ B)
    (k : ℕ) : ht ((X * Q).coeff k) ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa [coeff_X_mul] using hQ k

private theorem coeffLeAdd_11 {Q : F[X]} {a : F} {b B : ℝ} (hB : 0 ≤ B) (ha : ht a ≤ b)
    (hQ : ∀ k, ht (Q.coeff k) ≤ B) (k : ℕ) : ht (((X - C a) * Q).coeff k) ≤ 2 * B + b + 1 := by
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [sub_mul, coeff_sub, coeff_C_mul]
  have h₁ := subLeLog ((X * Q).coeff k) (a * Q.coeff k)
  have h₂ := mulLeAdd_2 a (Q.coeff k)
  linarith [coeffLeH hB hQ k, hQ k]

private theorem prodLeCard_18 (b : ℝ) (hb : 0 ≤ b) (s : Multiset F) :
    (∀ r ∈ s, ht r ≤ b) →
      ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ (2 ^ s.card - 1) * (b + 1) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ k
    rcases eq_or_ne k 0 with rfl | hk <;> simp [coeff_one, *]
  | cons a s ih =>
    intro hs k
    have hQ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have hpowImpl : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    have hB : 0 ≤ (2 ^ s.card - 1) * (b + 1) := mul_nonneg (by linarith) (by linarith)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    refine (coeffLeAdd_11 hB (hs a (Multiset.mem_cons_self a s)) hQ k).trans_eq ?_
    ring

theorem gcongrInProof_4 : NumberFieldMultisetCondition := by
  intro F _ _ s b hb hs k
  refine (prodLeCard_18 b hb s hs k).trans ?_
  gcongr
  linarith

end Corollaries.EffectiveNumberFieldBounds
