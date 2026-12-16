import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.CardModulus

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
open Ideal in
private theorem isCoprimeIffMul (I : Ideal (𝓞 K)) (a : 𝓞 K) :
    IsCoprime (span {a}) I ↔ ∃ u : 𝓞 K, u * a - 1 ∈ I := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hi
    refine ⟨u, ?_⟩
    have : u * a - 1 = -j := by rw [← hij]; ring
    rw [this]
    exact I.neg_mem hj
  · rintro ⟨u, hu⟩
    refine ⟨u * a, Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩, 1 - u * a, ?_, by ring⟩
    have : 1 - u * a = -(u * a - 1) := by ring
    rw [this]
    exact I.neg_mem hu

open Ideal in
private theorem oneIdentity_336 (c : NumberFieldToFunIdealModulusData K) (htop : c.modulus = ⊤) (a : 𝓞 K) :
    modulusToFun c a = 1 := by
  by_cases ha : a = 0
  · simp [modulusToFun, ha, htop]
  · have h1 : c.toFun (span {a}) = embeddingOfIsReal c.infinitePlaceIsReal (a : K) := by
      rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top)]
      rfl
    have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
    simp only [modulusToFun, ha, ite_false]
    rw [h1, mulEqOne_38 _ ha']

open Ideal in
private theorem valueEqZero_1085 (c : NumberFieldToFunIdealModulusData K) (htop : c.modulus ≠ ⊤) {a : 𝓞 K}
    (ha : a ∈ c.modulus) : modulusToFun c a = 0 := by
  by_cases h0 : a = 0
  · simp [modulusToFun, h0, htop]
  · have hNeInProof : span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact h0
    have hnc : ¬ IsCoprime (span {a}) c.modulus := by
      rw [isCoprimeIffMul]
      rintro ⟨u, hu⟩
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = u * a - (u * a - 1) := by ring
      rw [this]
      exact c.modulus.sub_mem (c.modulus.mul_mem_left u ha) hu
    have hz : c.toFun (span {a}) = 0 := ((c.eq_zero_iff _ hNeInProof).mpr hnc)
    simp only [modulusToFun, h0, ite_false]
    rw [hz, zero_mul]

open Ideal in
private theorem oneIdentity_430 (c : NumberFieldToFunIdealModulusData K) {x : 𝓞 K} (hx : x ≠ 0)
    (h : x - 1 ∈ c.modulus) : modulusToFun c x = 1 := by
  have h1 : c.toFun (span {x}) = embeddingOfIsReal c.infinitePlaceIsReal (x : K) := by
    rw [c.map_span x hx h]
    rfl
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  simp only [modulusToFun, hx, ite_false]
  rw [h1, mulEqOne_38 _ hx']

open Ideal in
theorem modulusOneIdentityEq (c : NumberFieldToFunIdealModulusData K) {a b : 𝓞 K} (h : a - b ∈ c.modulus) :
    modulusToFun c a = modulusToFun c b := by
  by_cases htop : c.modulus = ⊤
  · rw [oneIdentity_336 c htop, oneIdentity_336 c htop]
  by_cases haM : a ∈ c.modulus
  · have hbMImpl : b ∈ c.modulus := by
      have : b = a - (a - b) := by ring
      rw [this]; exact c.modulus.sub_mem haM h
    rw [valueEqZero_1085 c htop haM, valueEqZero_1085 c htop hbMImpl]
  have hbMImpl : b ∉ c.modulus := by
    intro hb
    apply haM
    have : a = (a - b) + b := by ring
    rw [this]; exact c.modulus.add_mem h hb
  have ha0 : a ≠ 0 := fun h0 => haM (h0 ▸ c.modulus.zero_mem)
  have hb0Impl : b ≠ 0 := fun h0 => hbMImpl (h0 ▸ c.modulus.zero_mem)
  by_cases hcoImpl : IsCoprime (span {a}) c.modulus
  · obtain ⟨u, hu⟩ := (isCoprimeIffMul _ a).mp hcoImpl
    have hubImpl : u * b - 1 ∈ c.modulus := by
      have : u * b - 1 = (u * a - 1) - u * (a - b) := by ring
      rw [this]
      exact c.modulus.sub_mem hu (c.modulus.mul_mem_left u h)
    have hNeInProof : ∀ {x : 𝓞 K}, x - 1 ∈ c.modulus → x ≠ 0 := by
      intro x hx hx0
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = -(x - 1) := by rw [hx0]; ring
      rw [this]; exact c.modulus.neg_mem hx
    have singleIdentity := oneIdentity_430 c (hNeInProof hu) hu
    have evalIdentity := oneIdentity_430 c (hNeInProof hubImpl) hubImpl
    rw [mulIdentity_457] at singleIdentity evalIdentity
    have hu0 : modulusToFun c u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at singleIdentity; exact zero_ne_one singleIdentity
    exact mul_left_cancel₀ hu0 (singleIdentity.trans evalIdentity.symm)
  · have hcb : ¬ IsCoprime (span {b}) c.modulus := by
      intro hcb
      apply hcoImpl
      obtain ⟨u, hu⟩ := (isCoprimeIffMul _ b).mp hcb
      refine (isCoprimeIffMul _ a).mpr ⟨u, ?_⟩
      have : u * a - 1 = (u * b - 1) + u * (a - b) := by ring
      rw [this]
      exact c.modulus.add_mem hu (c.modulus.mul_mem_left u h)
    have hna : span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha0
    have hnb : span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb0Impl
    have matrixInProof_62 : c.toFun (span {a}) = 0 := (c.eq_zero_iff _ hna).mpr hcoImpl
    have subringInProof_19 : c.toFun (span {b}) = 0 := (c.eq_zero_iff _ hnb).mpr hcb
    simp only [modulusToFun, ha0, hb0Impl, ite_false]
    rw [matrixInProof_62, subringInProof_19, zero_mul, zero_mul]

end LSeriesContinuation

end DeductionImpl
