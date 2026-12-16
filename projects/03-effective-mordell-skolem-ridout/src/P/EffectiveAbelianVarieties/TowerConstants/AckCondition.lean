module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition3
public import Mathlib.Computability.Ackermann

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open NumberField Module

theorem eRealCoeLeCoeIff {C C' : ℕ → ℕ → ℕ → ℕ} (h : IntermediateFieldAlgebraicClosure_16 C)
    (hC : ∀ g n d, C g n d ≤ C' g n d) : IntermediateFieldAlgebraicClosure_16 C' := by
  intro g n d K _ A hd hg fMembership S hS m hm
  refine (h g n d K A hd hg fMembership S hS m hm).trans (EReal.coe_le_coe_iff.mpr ?_)
  have : (C g n d : ℝ) ≤ C' g n d := by exact_mod_cast hC g n d
  linarith

def ackInProof_2 (r x : ℕ) : ℕ := ack r (x + 5)

def AckCondition_16 : Prop :=
  ∀ (r : ℕ) (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (L₁ L₂ R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ)
    (b : ℕ → ℕ → ℝ), r ≤ 26 → (∀ g n, M₁ g n ≤ ackInProof_2 r (g + n)) →
    (∀ g n M d, C₁ g n M d ≤ ackInProof_2 r (g + n + M + d)) → (∀ g, L₁ g ≤ ackInProof_2 r g) →
    (∀ g, L₂ g ≤ ackInProof_2 r g) → (∀ g, R g ≤ ackInProof_2 r g) →
    (∀ g M, N g M ≤ ackInProof_2 r (g + M)) → (∀ g M, δ g M ≤ ackInProof_2 r (g + M)) →
    (∀ g M, 1 ≤ b g M * ackInProof_2 r (g + M)) → ∀ g n d,
      subalgebraRange (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
        (fun g n M d => C₁ g n M d + ⌈logFactorial_2 N δ b g M d⌉₊) factorialInProof_49
        logFactorial g n d ≤ ack 40 (g + n + d + 5)

theorem ackGt_25 (hA : AckCondition_16) {r : ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : MatrixSiegelCondition_21 M₁ C₁) (hP : ArithmeticAbelianHeightsCondition_34 L₁ N) (hT : ArithmeticAbelianHeightsCondition_62 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → MatrixSiegelCondition_10 g M hM)
    (hD : FactorialCondition_4) (hb : IntermediateFieldAlgebraicClosure_9) (hgen : IntermediateFieldAlgebraicClosure_8)
    (hDense : AbelianVarietyToOverCondition) (hr : r ≤ 26) (hAckBound_5 : ∀ g n, M₁ g n ≤ ackInProof_2 r (g + n))
    (hAckBound_2 : ∀ g n M d, C₁ g n M d ≤ ackInProof_2 r (g + n + M + d))
    (hAckBound_3 : ∀ g, L₁ g ≤ ackInProof_2 r g) (hAckBound_4 : ∀ g, L₂ g ≤ ackInProof_2 r g)
    (hAckBound : ∀ g, R g ≤ ackInProof_2 r g) (bN : ∀ g M, N g M ≤ ackInProof_2 r (g + M))
    (powBoundInProof_293 : ∀ g M, δ g M ≤ ackInProof_2 r (g + M)) (bbImpl : ∀ g M, 1 ≤ b g M * ackInProof_2 r (g + M)) :
    IntermediateFieldAlgebraicClosure_16 fun g n d => ack 40 (g + n + d + 5) :=
  eRealCoeLeCoeIff (subalgebraRangeGtLogFactorial hθ hP hT hR hC hD hb hgen hDense)
    (hA r M₁ C₁ L₁ L₂ R N δ b hr hAckBound_5 hAckBound_2 hAckBound_3 hAckBound_4 hAckBound bN powBoundInProof_293 bbImpl)

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
