import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.ModulusOneIdentityEq

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
noncomputable def toFunInProof (c : NumberFieldToFunIdealModulusData K) (J : Ideal (𝓞 K)) (x : K) : ℂ :=
  if h : ∃ a : 𝓞 K, (a : K) = x then modulusToFun c h.choose / c.toFun J else 0

theorem toFunIdentity (c : NumberFieldToFunIdealModulusData K) (J : Ideal (𝓞 K)) (a : 𝓞 K) :
    toFunInProof c J (a : K) = modulusToFun c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb : h.choose = a := RingOfIntegers.ext h.choose_spec
  unfold toFunInProof
  rw [dite_eq_left h, hb]

theorem toFunIdentity_5 (c : NumberFieldToFunIdealModulusData K) (J : Ideal (𝓞 K)) (ε : (𝓞 K)ˣ) (x : K) :
    toFunInProof c J ((ε : 𝓞 K) * x) * embeddingOfIsReal c.infinitePlaceIsReal ((ε : 𝓞 K) : K) = toFunInProof c J x := by
  have hε : ((ε : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  by_cases hx : ∃ a : 𝓞 K, (a : K) = x
  · obtain ⟨a, rfl⟩ := hx
    have e : ((ε : 𝓞 K) : K) * (a : K) = (((ε : 𝓞 K) * a : 𝓞 K) : K) := by push_cast; rfl
    rw [e, toFunIdentity, toFunIdentity, mulIdentity_617]
    have hs := mulEqOne_38 c.infinitePlaceIsReal hε
    calc embeddingOfIsReal c.infinitePlaceIsReal ((ε : 𝓞 K) : K) * modulusToFun c a / c.toFun J * embeddingOfIsReal c.infinitePlaceIsReal ((ε : 𝓞 K) : K)
        = (embeddingOfIsReal c.infinitePlaceIsReal ((ε : 𝓞 K) : K) * embeddingOfIsReal c.infinitePlaceIsReal ((ε : 𝓞 K) : K)) * modulusToFun c a
            / c.toFun J := by ring
      _ = modulusToFun c a / c.toFun J := by rw [hs, one_mul]
  · have hx' : ¬ ∃ a : 𝓞 K, (a : K) = (ε : 𝓞 K) * x := by
      rintro ⟨b, hb⟩
      apply hx
      refine ⟨((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b, ?_⟩
      have h1 : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 := by
        rw [← map_mul (algebraMap (𝓞 K) K), Units.inv_mul, map_one]
      calc ((((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b : 𝓞 K) : K)
          = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (b : K) := map_mul (algebraMap (𝓞 K) K) _ _
        _ = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) * x := by rw [hb, mul_assoc]
        _ = x := by rw [h1, one_mul]
    unfold toFunInProof
    rw [dite_eq_right hx', dite_eq_right hx, zero_mul]

theorem toFunIdentity_7 (c : NumberFieldToFunIdealModulusData K) (J : Ideal (𝓞 K)) {x m : K}
    (hx : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K))
    (hm : m ∈ ((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    toFunInProof c J (x + m) = toFunInProof c J x := by
  obtain ⟨x', hHxFractionalIdeal, hxe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx
  obtain ⟨m', hm', hme⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hm
  have hle : c.modulus * J ≤ c.modulus := Ideal.mul_le_left
  have hm1 : m' ∈ c.modulus := hle hm'
  have ex : ((x' : 𝓞 K) : K) = x := hxe
  have e : (((x' + m' : 𝓞 K)) : K) = x + m := by
    rw [← hxe, ← hme]
    exact map_add (algebraMap (𝓞 K) K) x' m'
  have hs : (x' + m') - x' ∈ c.modulus := by
    rw [add_sub_cancel_left]
    exact hm1
  rw [← e, ← ex, toFunIdentity, toFunIdentity, modulusOneIdentityEq c hs]

theorem toFunBound (c : NumberFieldToFunIdealModulusData K) (J : Ideal (𝓞 K)) (x : K) :
    ‖toFunInProof c J x‖ ≤ ‖c.toFun J‖⁻¹ := by
  unfold toFunInProof
  split_ifs with h
  · rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) (normLeOneInProof_14 c _)
  · rw [norm_zero]
    exact inv_nonneg.2 (norm_nonneg _)

end LSeriesContinuation

end DeductionImpl
