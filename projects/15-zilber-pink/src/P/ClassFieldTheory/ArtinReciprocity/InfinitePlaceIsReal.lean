import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrierDistinct
import P.ClassFieldTheory.ArtinReciprocity.SumEqCard

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
noncomputable def arithmeticFunction (χ : QuotientCarrier K M m →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then (χ (quotientCarrier_3 h) : ℂ) else 0

noncomputable def infinitePlaceIsReal_4 (χ : QuotientCarrier K M m →* ℂˣ) : Finset {v : InfinitePlace K // v.IsReal} :=
  (quotientCarrierDistinct χ).choose

theorem arithmeticFunctionEqOne (χ : QuotientCarrier K M m →* ℂˣ) : arithmeticFunction χ ⊤ = 1 := by
  unfold arithmeticFunction
  rw [dite_eq_left (idealNeIsCoprime m), quotientCarrier_2, map_one, Units.val_one]

theorem arithmeticFunctionIdentity (χ : QuotientCarrier K M m →* ℂˣ) (I J : Ideal (𝓞 K)) :
    arithmeticFunction χ (I * J) = arithmeticFunction χ I * arithmeticFunction χ J := by
  unfold arithmeticFunction
  by_cases hI : I ≠ ⊥ ∧ IsCoprime I m
  · by_cases hJImpl : J ≠ ⊥ ∧ IsCoprime J m
    · rw [dite_eq_left (mulNeIsCoprime hI hJImpl), dite_eq_left hI, dite_eq_left hJImpl, quotientCarrier_4 hI hJImpl, map_mul,
        Units.val_mul]
    · rw [dite_eq_left hI, dite_eq_right hJImpl, mul_zero, dite_eq_right]
      rintro ⟨h0, hc⟩
      apply hJImpl
      refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).2⟩
      rintro rfl
      exact h0 (by rw [Ideal.mul_bot])
  · rw [dite_eq_right hI, zero_mul, dite_eq_right]
    rintro ⟨h0, hc⟩
    apply hI
    refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).1⟩
    rintro rfl
    exact h0 (by rw [Ideal.bot_mul])

theorem arithmeticFunctionLeOne [Finite (QuotientCarrier K M m)] (χ : QuotientCarrier K M m →* ℂˣ) (I : Ideal (𝓞 K)) :
    ‖arithmeticFunction χ I‖ ≤ 1 := by
  have := isCancelMulQuotientCarrier K M m
  unfold arithmeticFunction
  split_ifs with h
  · exact (normEqOne_15 _ _).le
  · rw [norm_zero]
    exact zero_le_one

theorem arithmeticFunctionIffIsCoprime (χ : QuotientCarrier K M m →* ℂˣ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    arithmeticFunction χ I = 0 ↔ ¬ IsCoprime I m := by
  unfold arithmeticFunction
  constructor
  · intro h hc
    rw [dite_eq_left ⟨hI, hc⟩] at h
    exact Units.ne_zero _ h
  · intro hc
    rw [dite_eq_right]
    rintro ⟨_, h⟩
    exact hc h

theorem arithmeticFunctionEqEmbeddingOfIs (χ : QuotientCarrier K M m →* ℂˣ) (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    arithmeticFunction χ (Ideal.span {a}) = ∏ v ∈ infinitePlaceIsReal_4 χ, modulusInProof (embedding_of_isReal v.2 (a : K)) := by
  unfold arithmeticFunction infinitePlaceIsReal_4
  rw [dite_eq_left (idealNeIsCoprime_2 ha h1)]
  exact (quotientCarrierDistinct χ).choose_spec a ha h1

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
