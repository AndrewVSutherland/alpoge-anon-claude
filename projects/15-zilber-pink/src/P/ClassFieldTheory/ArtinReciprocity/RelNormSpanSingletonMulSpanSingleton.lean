import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem oneNeZeroInProof_4 (m : Ideal (𝓞 K)) : EmbeddingOfIsRealCondition K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp

theorem EmbeddingOfIsRealCondition.mul {a b : 𝓞 K} (ha : EmbeddingOfIsRealCondition K M m a) (hb : EmbeddingOfIsRealCondition K M m b) :
    EmbeddingOfIsRealCondition K M m (a * b) := by
  obtain ⟨ha0, ha1Impl, hBMembershipEqLtOfLtOfLe⟩ := ha
  obtain ⟨hb0Impl, hb1, hNormEqLtOfLeOfLt_2⟩ := hb
  refine ⟨mul_ne_zero ha0 hb0Impl, ?_, fun v hvImpl => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ ha1Impl) hb1
  · have := mul_pos (hBMembershipEqLtOfLtOfLe v hvImpl) (hNormEqLtOfLeOfLt_2 v hvImpl)
    simpa [map_mul] using this

theorem topNeBotIdeal (I : Ideal (𝓞 K)) : IdealIsCoprimeCondition K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, oneNeZeroInProof_4 m, oneNeZeroInProof_4 m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left

theorem relNormInProof {I J : Ideal (𝓞 K)} (h : IdealIsCoprimeCondition K M m I J) : IdealIsCoprimeCondition K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, hCBound_2, hCNotMemAdjoin, he.symm⟩

theorem heMulNeZero {I J L : Ideal (𝓞 K)} (h₁ : IdealIsCoprimeCondition K M m I J)
    (h₂ : IdealIsCoprimeCondition K M m J L) : IdealIsCoprimeCondition K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hcCImpl, hComputableGt, heImpl⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, EmbeddingOfIsRealCondition.mul ha hc, EmbeddingOfIsRealCondition.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hCNotMemAdjoin.mul_left hcCImpl, hCBound_2.mul_left hComputableGt, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * I
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        rw [he]
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * J) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * L) := by
        rw [heImpl]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring

theorem heMulNeZero_2 {I J I' J' : Ideal (𝓞 K)} (h : IdealIsCoprimeCondition K M m I J)
    (h' : IdealIsCoprimeCondition K M m I' J') : IdealIsCoprimeCondition K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hcCImpl, hComputableGt, heImpl⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, EmbeddingOfIsRealCondition.mul ha hc, EmbeddingOfIsRealCondition.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    hCNotMemAdjoin.mul_left hcCImpl, hCBound_2.mul_left hComputableGt, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, heImpl]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring

theorem mulAssocMulRightCancel {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : IdealIsCoprimeCondition K M m (I * L) (J * L)) : IdealIsCoprimeCondition K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, hCNotMemAdjoin, hCBound_2, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he

theorem mulNeIsCoprime {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hJImpl : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 hJImpl.1, hI.2.mul_left hJImpl.2⟩

theorem idealNeIsCoprime (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left

theorem idealNeIsCoprime_2 {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
