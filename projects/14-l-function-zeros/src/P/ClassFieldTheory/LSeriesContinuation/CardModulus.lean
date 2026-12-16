import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.InfinitePlaceEqOne

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal Classical in
noncomputable def modulusToFun (c : NumberFieldToFunIdealModulusData K) (a : 𝓞 K) : ℂ :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * embeddingOfIsReal c.infinitePlaceIsReal (a : K)

noncomputable def cardModulus (c : NumberFieldToFunIdealModulusData K) : ℂ :=
  (Nat.card (𝓞 K ⧸ c.modulus) : ℂ)⁻¹ * ∑ᶠ x : 𝓞 K ⧸ c.modulus, modulusToFun c (Quotient.out x)

open Ideal in
private theorem toFunIdentity_9 (c : NumberFieldToFunIdealModulusData K) (h : c.modulus = ⊤) {b : 𝓞 K} (hb : b ≠ 0) :
    c.toFun (span {b}) = embeddingOfIsReal c.infinitePlaceIsReal (b : K) := by
  have hm : b - 1 ∈ c.modulus := by rw [h]; exact Submodule.mem_top
  rw [c.map_span b hb hm]
  rfl

omit [NumberField K] in
private theorem valueNeZero_464 {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha

open Ideal Classical in
theorem mulIdentity_457 (c : NumberFieldToFunIdealModulusData K) (a b : 𝓞 K) : modulusToFun c (a * b) = modulusToFun c a * modulusToFun c b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [modulusToFun, mul_zero, ite_true]
      split_ifs <;> simp
    · simp only [modulusToFun, zero_mul, ite_true, if_neg hb]
      split_ifs with h
      · rw [toFunIdentity_9 c h hb, mulEqOne_38 _ (valueNeZero_464 hb), one_mul]
      · simp
  · by_cases hb : b = 0
    · subst hb
      simp only [modulusToFun, mul_zero, ite_true, if_neg ha]
      split_ifs with h
      · rw [toFunIdentity_9 c h ha, mulEqOne_38 _ (valueNeZero_464 ha), mul_one]
      · simp
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [modulusToFun, if_neg ha, if_neg hb, if_neg hab]
      rw [← Ideal.span_singleton_mul_span_singleton, c.map_mul]
      have : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by push_cast; rfl
      rw [this, mulIdentity_607 _ (valueNeZero_464 ha) (valueNeZero_464 hb)]
      ring

open Ideal Classical in
theorem mulIdentity_617 (c : NumberFieldToFunIdealModulusData K) (ε : (𝓞 K)ˣ) (a : 𝓞 K) :
    modulusToFun c ((ε : 𝓞 K) * a) = embeddingOfIsReal c.infinitePlaceIsReal ((ε : 𝓞 K) : K) * modulusToFun c a := by
  have he : (ε : 𝓞 K) ≠ 0 := Units.ne_zero ε
  by_cases ha : a = 0
  · subst ha
    simp only [modulusToFun, mul_zero, ite_true]
    split_ifs with h
    · have h1 := toFunIdentity_9 c h he
      rw [Ideal.span_singleton_eq_top.mpr ε.isUnit, c.map_top] at h1
      rw [← h1, mul_one]
    · simp
  · have hSingleIdentityDivisibility : (ε : 𝓞 K) * a ≠ 0 := mul_ne_zero he ha
    simp only [modulusToFun, if_neg ha, if_neg hSingleIdentityDivisibility]
    rw [Ideal.span_singleton_mul_left_unit ε.isUnit a]
    have : (((ε : 𝓞 K) * a : 𝓞 K) : K) = ((ε : 𝓞 K) : K) * (a : K) := by push_cast; rfl
    rw [this, mulIdentity_607 _ (valueNeZero_464 he) (valueNeZero_464 ha)]
    ring

open Classical in
theorem normLeOneInProof_14 (c : NumberFieldToFunIdealModulusData K) (a : 𝓞 K) : ‖modulusToFun c a‖ ≤ 1 := by
  unfold modulusToFun
  split_ifs with h1 h2
  · simp
  · simp
  · rw [norm_mul, normEqOne_14 _ (valueNeZero_464 h1), mul_one]
    exact c.norm_le_one _

open Ideal Classical in
theorem toFunEqMul (c : NumberFieldToFunIdealModulusData K) {a : 𝓞 K} (ha : a ≠ 0) :
    c.toFun (span {a}) = modulusToFun c a * embeddingOfIsReal c.infinitePlaceIsReal (a : K) := by
  simp only [modulusToFun, if_neg ha]
  rw [mul_assoc, mulEqOne_38 _ (valueNeZero_464 ha), mul_one]

end LSeriesContinuation

end DeductionImpl
