import P.FaltingsHeightBounds.SmoothPlaceValuations.CoordBlowupChartRing
import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2
import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.LangSilvermanBound.LeSupMemRangeSuccIffNe
import P.EffectiveAbelianVarieties.LangSilvermanBound.AbelianSetting

namespace Arithmetic.AckermannBounds.CharZeroModelCondition_8
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.RelativeForm Arithmetic.V.EffectiveForm Arithmetic.AckermannBounds.PairFilterLogUpdateCommData Arithmetic.AckermannBounds.ComputableConstTheory Arithmetic.AckermannBounds.AckWithReducibleTheory_2
open ExplicitAbelianVarieties ExplicitAbelianVarieties.RelativeFormImpl NumberField Module
open scoped Nat

open FreeRingAckTheory in
theorem locInProof_2 : RelativeForm.DualDualConditionExpansionData := ⟨algebraMapMapRingHom, hcoeffHderivFreeRing_2, hcoeffHderivFreeRing, freeRingHruleMatrix, freeRingFilterCondition, evalIdentity_64,
  factsHprodFreeRing, evalIdentity_25, hgenCoeff, submoduleCarrier, valuationSubringInProof_21, ackGt, _, _, AckDualTheory.factorialGtAck⟩

private theorem logNonneg_2 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem ackGt_45 (G M : ℕ) (M₀ : M ≠ 0) (hM : (ack 9 (G + 5))! ∣ M) : NumberFieldLogHeightCondition_4 G M fun d => ack 23 (G + M + d + 5) := by
  intro L _ _ z
  obtain ⟨y, hy, e⟩ := z.logHeightIdentity_4 M₀
  have h := (ackGt_21 G 0).2 M (Nat.pos_of_ne_zero M₀) hM z.Ω z.pNeEval L z.i y hy
  have le : ((G + 2 : ℕ) : ℝ) ≤ ack 23 (G + M + finrank ℚ L + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have D₀ := logNonneg_2 L
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, e] at h
  push_cast at le
  nlinarith [mul_le_mul_of_nonneg_right le D₀, Height.logHeight_nonneg z.y, mul_nonneg G.cast_nonneg D₀]

private theorem logLePow_2 {H M₀ C : ℕ → ℕ} (h : ValuationCondition H) (hM : ∀ t, M₀ t ≤ H t) (hC : ∀ t, C t ≤ H t) (g d : ℕ) :
    g * ((factorialInProof_155 (fun G => (M₀ G)!) C g d + 7) * factorialInProof_155 (fun G => (M₀ G)!) C g d) ≤ H^[200] (g + d) := by
  have hg : g ≤ H^[0] (g + d) := show g ≤ g + d by omega
  have hd : d ≤ H^[0] (g + d) := show d ≤ g + d by omega
  have hδ : denseInProof (8 * g) 4 ≤ H^[20] (g + d) := by
    unfold denseInProof
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax
      | apply h.derivIdealSheafIterate_pow_le
  have hc : factorialInProof_155 (fun G => (M₀ G)!) C g d ≤ H^[190] (g + d) := by
    have hL : factorialInProof_118 (fun G => (M₀ G)!) (8 * g) ≤ H^[40] (g + d) := by
      unfold factorialInProof_118
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply arithmeticCondition_14 h hM
        | apply h.mulLeMax | apply h.factorialLeExp
    unfold factorialInProof_155
    generalize factorialInProof_118 _ _ = M at hL
    have hD : d * factorialInProof_15 (8 * g) 1 M ≤ H^[80] (g + d) := by
      unfold factorialInProof_15
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le
        | apply h.factorialLeExp
    unfold relativeForm BotLtDvdMulTheory.factorialInProof_70
    generalize d * factorialInProof_15 (8 * g) 1 M = D at hD
    generalize denseInProof (8 * g) 4 = δ at hδ
    dsimp only
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply arithmeticCondition_14 h hC
      | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.factorialLeExp
  generalize factorialInProof_155 _ C g d = c at hc
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply h.add_memInProof | apply h.mulLeMax

theorem heightBelow {K : Type} [Field K] [NumberField K] {A : AbelianHeights.AbelianVariety K} {m H H'}
    (h : HeightBelowInProof K A m H) (le : H ≤ H') : HeightBelowInProof K A m H' :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩⟩

theorem ackGt_42 (isOpenMemTarget : SubmonoidConditionCondition_4) (cover : ArithmeticAbelianHeightsCondition_5) : EventuallyFunctionFieldCondition_3 fun g d => ack 26 (g + d + 5) := by
  intro K _ A S good m hm H intermediateFieldAlgebraicNumbers
  refine heightBelow (isOpenMemTarget _ (cover locInProof_2.freeRingFilterCondition _ (fun t => ack 23 (t + 5))
    (fun _ _ k => ack_mono_right 23 (Nat.add_le_add_right k 5)) (fun _ => Nat.factorial_ne_zero _) ackGt_45)
      K A S good m hm H intermediateFieldAlgebraicNumbers) (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_))
  · exact ((xLeAck (m := 24) (by omega) (logLePow_2 (M₀ := fun G => ack 9 (G + 5)) (valuationConditionAck (by omega))
      (fun t => (ack_mono_left _ (by omega)).trans (monomialLeCard (m := 23) (by omega) t))
      (monomialLeCard (m := 23) (by omega)) _ _) (by omega)).trans (ackBound_8 25 5 _)).trans_eq
        (congrArg _ (add_comm _ _))
  · exact add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (logNonneg_2 K)

theorem ackGt_40 (isOpenMemTarget : EventuallyFunctionFieldCondition_3 fun g d => ack 26 (g + d + 5)) :
    HeightBelowCondition fun g d => 3 * ack 28 (g + d + 5) := by
  intro K _ A S good m hm
  refine heightBelow (isOpenMemTarget K A S good m hm _ (AckDualTheory.ackGt_6 0 K A S good m hm)) ?_
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (logNonneg_2 K)
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self s₀ d₁
  have low := div_nonneg s₀ (zero_le_one.trans d₁)
  have c₁ : ((A.dim + 2 : ℕ) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have c₂ : (ack 26 (A.dim + finrank ℚ K + 5) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (ack_mono_left _ (by omega))
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, add_assoc (1 : ℝ)]
  push_cast at c₁ ⊢
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize _ + Real.log _ = s at s₀ le
  nlinarith [mul_le_mul c₁ le low (by positivity), mul_le_mul_of_nonneg_right c₂ s₀, Nat.cast_nonneg (α := ℝ) A.dim,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.dim) low]

end Arithmetic.AckermannBounds.CharZeroModelCondition_8

namespace AbelianSetting
open NumberField Module AbelianVariety Arithmetic.AbelianHeights.RelativeForm Arithmetic.AckermannBounds.CharZeroModelCondition_8

def IsDenseSubmoduleCondition_4 (c : ℕ → ℕ → ℕ) : Prop := ArithmeticAbelianHeightsCondition_39 c fun {K _ A} P q C => A.dimension ≠ 0 → IsDense (submoduleInProof_155 P) →
  1 ≤ C * q ∧ ∀ m, m.Regular → HeightBelowInProof K A.arithmeticAbelianHeights_229 m (C * (1 + Real.log |(discr K : ℝ)|) * q)

theorem addGt_159 {c C : ℕ → ℕ → ℕ} (supportLeLog : IsDenseSubmoduleCondition c) (h : HeightBelowCondition C) :
    IsDenseSubmoduleCondition_4 fun g d => (C g d + 1) * c g d := by
  intro K _ A m X P q hq g₀ dense
  obtain ⟨S, good, sum⟩ := supportLeLog K A m X P q hq g₀ dense
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.dimension (finrank ℚ K))
  refine ⟨?_, fun f hf => heightBelow (h K A.arithmeticAbelianHeights_229 S (fun w hw => (good w hw).arithmeticAbelianHeights_229) f hf) ?_⟩
  · push_cast
    nlinarith
  · change (C A.dimension _ : ℝ) * _ ≤ _
    push_cast
    generalize ∑ w ∈ S, Real.log _ = s at s₀ sum
    generalize Real.log _ = D at D₀
    have key : 1 + s + D ≤ (1 + D) * (c A.dimension (finrank ℚ K) * q) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key C₀]

end AbelianSetting
