import P.EffectiveLogDerivatives.AckermannBounds.AckBound
import P.EffectiveAbelianVarieties.TowerConstants.AckGt
import P.FaltingsHeightBounds.NeronModels.RelationsSmooth

namespace Arithmetic.AckermannBounds.AckWithReducibleTheory_2
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.ThetaEmbeddingBounds Arithmetic.V.EffectiveForm Arithmetic.AckermannBounds.PairFilterLogUpdateCommData Arithmetic.AckermannBounds.ComputableConstTheory ExplicitAbelianVarieties
open scoped Nat

theorem locInProof_2 : DualDualConditionExpansionData := by
  have existsMemOfMeasureNeZeroOfAe := evalNeEq lamLamBound arithmeticAbelianHeights_11
  have reflInProof_13 : MatrixSiegelCondition_27 := arithmeticAbelianHeights_131 HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv
  have hU := leAntisymmInProof nonnegativeGtIsIntegral
  have hT := intermediateFieldInclusion hU
  exact ⟨valuationMembershipValuation, algebraicClosureIntermediateField, topFormModelSmulAssoc,
    algebraMapInProof_35
      (algebraMapInProof_23 (charZeroCharZeroOfInjectiveAlgebra_5 valuationUniformSpace))
      (primeCharZero (arithmeticAbelianHeights_102 arithmeticAbelianHeights_22 hT))
      (charZeroCharZeroOfInjectiveAlgebra_11 (unfoldIntermediateField hU) (hOMembership_2
        (charZeroCharZeroOfInjectiveAlgebra_3 hU arithmeticAbelianHeights_22 hT)))
      (hrankValuation (hrankHcase_2 hrankIntermediateField hU)),
    existsMaxImageUniv_3 (subtypeDivEqZeroIff lamBoundAlgebraMap),
    arithmeticAbelianHeights_68 lamBoundAlgebraMap lamLamBound arithmeticAbelianHeights_11 reflInProof_13
      twoPosUnfoldNe
      (twoPos HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv inlInrNe valuePos_72)
      valuePos_119 (mulPosHnorm hquotCIdentity_3
        (fun _ => ⟨2, two_pos, fun _ hM hd => kerNormNeZeroIff hM (even_iff_two_dvd.mpr hd)⟩)
        lamLamBound existsMemOfMeasureNeZeroOfAe reflInProof_13 (differentiableOnUnivDifferentiable lamLamBound existsMemOfMeasureNeZeroOfAe))
      evalNeEq differentiableOnUnivDifferentiable mulPosDvd mulPosDvdMulRight_2
      mulPosDvdTrans_3 dvdMulOfDvdLeftDvdMulR sumIdentity_186,
    factorialKer_2, arithmeticAbelianHeights_42, isPrimeInProof_7, algebraMapToAlgebra,
    normalizedFactorsIdeal, arithmeticAbelianHeights_144⟩

noncomputable def expSubringMinFactorial : ℕ → ℕ :=
  expSubring naturalInProof_12 naturalInProof_15 minFactorial_2 (fun _ => 4) (fun _ => 12) factorialInProof_46

theorem ackBoundValuePos : ArithmeticAbelianHeightsCondition_43 expSubringMinFactorial factorialInProof_61 factorialInProof_66 factorialInProof_154 :=
  mulGt_26 (expGt_17 ackBound_21.1.1 ackBound_21.1.2.1
    (B := minFactorial_2) arithmeticAbelianHeights_48 valuePos_70
    (valuePos_61 hpropHM_2 HomBindEvenIffTwoDvdTheory.zIdentityNeIff) ackBound_21.1.2.2)
    factorialGt_3 valuePos_51 fun _ _ hM hd => arithmeticAbelianHeights_21 hM hd

def factorialInProof_161 (g M : ℕ) : ℕ := factorialInProof_61 g M * (factorialInProof_66 g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g

theorem logBound_281 (g M : ℕ) : Real.log (factorialInProof_61 g M * (factorialInProof_66 g M)! ^ (6 * g) : ℕ) -
    Real.log ((2 * Real.pi) ^ g * √(factorialInProof_154 g M)) ≤ factorialInProof_161 g M := by
  have hA : (1 : ℝ) ≤ (16 * (2 * (g + 1)!) ^ g : ℕ) := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity))
  have hb : factorialInProof_154 g M = ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ)⁻¹ := by
    rw [factorialInProof_154, one_div_pow]; push_cast; field_simp
  rw [factorialInProof_161, Nat.cast_add, hb]
  generalize ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ) = A at hA
  have h₁ := Real.log_nonneg (one_le_pow₀ (n := g) (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
  have h₂ := Real.log_le_self (zero_le_one.trans hA)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_inv]
  linarith [Real.log_le_self (Nat.cast_nonneg (factorialInProof_61 g M * (factorialInProof_66 g M)! ^ (6 * g)))]

theorem locLogBound_2 (S : Neron.BirationalData) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : ThetaNullHeight.MatrixSiegelCondition_20 M₁ C₁)
    {C : ℕ → ℕ → ℕ → ℕ}
    (le : ∀ g n d, rootAck M₁ (fun g => expSubringMinFactorial g * expSubringMinFactorial g) C₁ factorialInProof_161 g n d ≤ C g n d) :
    IsNeronIsProperCondition ∧ EventuallyFunctionFieldCondition C ∧ NumberFieldAbelianVarietyCondition_7 C :=
  hyperbolicGtAck locInProof_2 S hθ ackBoundValuePos (fun g M hM hd =>
    coneDifferentiableRingHom g M hM ((ackBoundValuePos g).2 M hM hd).2.2.2.2.1) logBound_281 le

theorem rootAckLePow {H : ℕ → ℕ} (h : ValuationCondition H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ) :
    rootAck M₁ (fun g => L₁ g * L₂ g * L₃ g * (L₁ g * L₂ g * L₃ g)) (fun g n M d => C₁ (g + n + M + d))
      (fun g M => N g M * (δ g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g) g n d ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.powBoundInProof_4 (h.add_memInProof hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  unfold rootAck factorialInProof_49
  refine h.add_memInProof (i := 199) (h.add_memInProof (i := 198) ?_ (infinitePlaceLeLogHeight h (n := 100) 97 ?_ fun _ _ => ?_)) ?_
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply two hM | apply two hN
    | apply two hδ | apply arithmeticCondition_14 h h₁ | apply arithmeticCondition_14 h h₂ | apply arithmeticCondition_14 h h₃ | apply arithmeticCondition_14 h hC
    | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp | beta_reduce

theorem ackGt_22 (S : ThetaNullHeight.BirationalData) (S' : Neron.BirationalData) {M₃ : ℕ → ℕ → ℕ} (hA : ThetaNullHeight.LiftPositivityCondition_3 M₃)
    (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) :
    IsNeronIsProperCondition ∧ (EventuallyFunctionFieldCondition fun g n d => ack 28 (g + n + d + 5)) ∧ NumberFieldAbelianVarietyCondition_7 fun g n d => ack 28 (g + n + d + 5) := by
  have hN := expSuccUnfoldExp
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (monomialLeCard (m := 25) (by omega) _)
  refine locLogBound_2 S' (ackGt_9 S hA) fun g n d => ?_
  rw [Nat.add_comm _ 5]
  exact (xLeAck (m := 26) (by omega) (rootAckLePow (C₁ := fun t => ack 23 (t + 5)) (valuationConditionAck (by omega))
    (fun g n => up (ackBound_22 hM g n) (by omega)) (fun g M => up ((ackBound_21.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (ackCondition_5 g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) ackCondition_4 ackBoundAckMonoLeft
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (ackBoundAckMonoLeft g) (by omega)) (fun t => up le_rfl (by omega)) g n d) (by omega)).trans
      (ackBound_8 27 5 _)

end Arithmetic.AckermannBounds.AckWithReducibleTheory_2
