import P.FaltingsHeightBounds.SmoothModels.HeightConjectureIffRoot
import P.FaltingsHeightBounds.GaussValuationResidues.MonotoneFactorialCondition

namespace Arithmetic.AckermannBounds.AckDualTheory
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.ThetaEmbeddingBounds Arithmetic.V.EffectiveForm Arithmetic.AckermannBounds.PairFilterLogUpdateCommData Arithmetic.AckermannBounds.ComputableConstTheory
open Arithmetic.AckermannBounds.AckWithReducibleTheory_2 ExplicitAbelianVarieties
open scoped Nat

noncomputable def existsLogCard (g n : ℕ) : ℕ :=
  8 * arithmeticDual_2 factorialInProof_156 (8 * g) n * (expSubringMinFactorial (8 * g) * expSubringMinFactorial (8 * g))

theorem valuePos_15 (g n : ℕ) : 0 < existsLogCard g n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (ackGt_13 _ n).1) (Nat.mul_pos (ackBoundValuePos _).1 (ackBoundValuePos _).1)

theorem mulGt_28 : MatrixSiegelCondition_75 (fun g => expSubringMinFactorial g * expSubringMinFactorial g) fun g M => factorialInProof_161 g M :=
  (mulPosHmult (intermediateFieldInProof_54 locInProof_2.algebraicIndependentIdentity locInProof_2.spanBound_3 locInProof_2.form valuationSubringInProof_21 hindepHspan
    (proCondition locInProof_2.algebraicIndependentIdentity valuationSubringInProof_21) (arithmeticAbelianHeights_140 locInProof_2.abelianSetting_2 (neron_2 valuationSubringInProof_21)))
    hmultHy haveIOfAlgebraMapEq _ _ _ _ _ ackBoundValuePos (fun g => (ackBoundValuePos g).1) fun g M hM hd =>
      coneDifferentiableRingHom g M hM ((ackBoundValuePos g).2 M hM hd).2.2.2.2.1).mono logBound_281

theorem logLePow_2 {H : ℕ → ℕ} (h : ValuationCondition H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ)
    {R : ℕ → ℕ → ℕ} (hR : R g n = 8 * M₁ (8 * g) n *
      (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g) * (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g)))) :
    factorialInProof_95 R C₁ g n d + (N (8 * g) (R g n) * (δ (8 * g) (R g n))! ^ (6 * (8 * g)) +
      16 * (2 * (8 * g + 1)!) ^ (8 * g)) + 1 ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.powBoundInProof_4 (h.add_memInProof hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  have hR' : R g n ≤ H^[30] (g + n + d) := by
    rw [hR]
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply two hM | apply arithmeticCondition_14 h h₁
      | apply arithmeticCondition_14 h h₂ | apply arithmeticCondition_14 h h₃ | apply h.mulLeMax
  have hS : g + R g n + d ≤ H^[32] (g + n + d) :=
    h.add_memInProof (i := 31) (h.add_memInProof (i := 30) (h.up hg (by omega)) hR') (h.up hd (by omega))
  have hD : BotLtDvdMulTheory.factorialInProof_4 (g + R g n + d) ≤ H^[100] (g + n + d) := by
    unfold BotLtDvdMulTheory.factorialInProof_4
    repeat' with_reducible first
      | exact h.up hS (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
      | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp
  unfold factorialInProof_95 BotLtDvdMulTheory.factorialInProof_70
  generalize BotLtDvdMulTheory.factorialInProof_4 (g + R g n + d) = D at hD
  generalize R g n = r at hR'
  clear hR hS
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply two hN | apply two hδ
    | apply arithmeticCondition_14 h hC | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp

theorem factorialLeAck (g n d : ℕ) : factorialInProof_95 existsLogCard (fun t => ack 23 (t + 5)) g n d +
    factorialInProof_161 (8 * g) (existsLogCard g n) + 1 ≤ ack 28 (g + n + d + 5) := by
  have hN := expSuccUnfoldExp
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (monomialLeCard (m := 25) (by omega) _)
  rw [Nat.add_comm _ 5]
  exact (xLeAck (m := 26) (by omega) (logLePow_2 (C₁ := fun t => ack 23 (t + 5)) (valuationConditionAck (by omega))
    (fun g n => up (ackBound_22 ackBound_31 g n) (by omega))
    (fun g M => up ((ackBound_21.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (ackCondition_5 g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) ackCondition_4 ackBoundAckMonoLeft
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (ackBoundAckMonoLeft g) (by omega)) (fun t => up le_rfl (by omega)) g n d rfl) (by omega)).trans
      (ackBound_8 27 5 _)

theorem submoduleInProof_56 : MatrixSiegelCondition_72 ∧ MatrixSiegelCondition_71 ∧ MatrixSiegelCondition_116 :=
  ⟨dvdDvdHclosedHcone_2 valuePosLt_2.2 valuePosLt_2.1 arithmeticAbelianHeights_125
      twoPosUnfoldNe, hformDifferentiableHquotCIdentity valuePosLt_2.2 arithmeticAbelianHeights_125,
    hconeInProof (dvdDvdHclosedHcone valuePosLt_2.1 arithmeticAbelianHeights_125
      twoPosUnfoldNe) hformDifferentiable mvPolynomialAlgebraMap hquotCIdentity_3
      ringHomMemKer hgoodHcoordHshiftHgood⟩

end Arithmetic.AckermannBounds.AckDualTheory
