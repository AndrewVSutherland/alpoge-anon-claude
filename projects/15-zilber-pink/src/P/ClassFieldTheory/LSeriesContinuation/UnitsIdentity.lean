import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.ToFun
import P.ClassFieldTheory.LSeriesContinuation.IdealEqUnits
import P.ClassFieldTheory.LSeriesContinuation.IdealIdentity2
import P.ClassFieldTheory.LSeriesContinuation.IdealIdentity
import P.ClassFieldTheory.LSeriesContinuation.SumEqClassGroup

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem unitsIdentity_5 (c : NumberFieldToFunIdealModulusData K) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (hJImpl : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) {s : ℂ} (hs : 1 < s.re) :
    c.lSeriesCoeff s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
      ∑ i, ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
        mixedEmbeddingFundamentalCone (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ toFunInProof c (J i) x * embeddingOfIsReal c.infinitePlaceIsReal x) s := by
  classical
  set w : ℂ := ((Units.torsionOrder K : ℕ) : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  set g : Ideal (𝓞 K) → ℂ := fun P ↦ c.toFun P * ((Ideal.absNorm P : ℕ) : ℂ) ^ (-s) with hg
  have key : ∀ J : (Ideal (𝓞 K))⁰, IsCoprime (J : Ideal (𝓞 K)) c.modulus →
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
          c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        w⁻¹ * (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
          mixedEmbeddingFundamentalCone (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
            (fun x ↦ toFunInProof c J x * embeddingOfIsReal c.infinitePlaceIsReal x) s) := by
    intro J classGroup
    have hJ0Impl : (J : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
    have hcJ : c.toFun J ≠ 0 := fun h ↦ ((c.eq_zero_iff _ hJ0Impl).1 h) classGroup
    have hNLeJ : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact fun h ↦ hJ0Impl (Ideal.absNorm_eq_zero_iff.1 h)
    have hIdealDistinct_20 : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ hNLeJ h.1
    have htermImpl : ∀ I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
        c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
          (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s * (c.toFun J)⁻¹) *
            g (((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) * J) := by
      intro I
      simp only [hg]
      rw [map_mul Ideal.absNorm, Nat.cast_mul, natCast_mul_natCast_cpow, c.map_mul,
        cpow_neg ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ)]
      field_simp
    have hW : ∀ a : 𝓞 K, a ≠ 0 →
        (fun x ↦ toFunInProof c J x * embeddingOfIsReal c.infinitePlaceIsReal x) (a : K) =
          (fun P ↦ c.toFun P / c.toFun J) (Ideal.span {a}) := by
      intro a ha
      simp only
      rw [toFunIdentity, toFunEqMul c ha]
      ring
    rw [tsum_congr htermImpl, tsum_mul_left, idealIdentity_41 J g,
      idealEqUnits J _ (fun P ↦ c.toFun P / c.toFun J) hW s]
    have hinner : ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
        c.toFun ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) / c.toFun J *
          ((Ideal.absNorm ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        (c.toFun J)⁻¹ * ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
            g ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun P ↦ ?_
      simp only [hg]
      ring
    rw [hinner]
    field_simp
    rw [hw]
  rw [idealIdentity_32 c hs, sumEqClassGroup (summableIdeal c hs)]
  let e : ι ≃ ClassGroup (𝓞 K) := (Equiv.ofBijective _ hJImpl).trans (Equiv.inv _)
  rw [← e.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact key (J i) (hcop i)

end LSeriesContinuation

end DeductionImpl
