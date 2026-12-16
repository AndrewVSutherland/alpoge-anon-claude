import P.EffectiveLogDerivatives.AckermannBounds.ArithmeticDual
import P.EffectiveLogDerivatives.AckermannBounds.AckGt
import P.VojtaSharpForm.GermDepthBounds.AdjoinRange
import P.EffectiveVojtaInequality.HeightBounds.HzeroSingle
import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos
import P.EffectiveVojtaInequality.ModelProximityRelations.LeadGcongr
import P.EffectiveVojtaInequality.ModelProximityRelations.HGGLead
import P.EffectiveLogDerivatives.TangentVectorBounds.HcardCard
import P.EffectiveLogDerivatives.AckermannBounds.HconstJump
import P.EffectiveLogDerivatives.AckermannBounds.HcardInl

namespace Arithmetic.AckermannBounds.AckWithReducibleTheory_2
open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.ThetaNullHeight Arithmetic.AbelianHeights.SizedThetaPresentations Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.AckermannBounds.PairFilterLogUpdateCommData Arithmetic.AckermannBounds.ComputableConstTheory ExplicitAbelianVarieties

theorem impPowLePowRight {e e' : ℕ → ℕ} (h : MvPolynomialCardCondition_7 e e) (le : ∀ g, e g ≤ e' g) : MvPolynomialCardCondition_7 e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem towerLeAck_2 {K : ℕ → ℕ} (h : ValuationCondition K) (g : ℕ) : V.SharpForm.towerInProof_2 g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.mulLeMax (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.powBoundInProof_54 g))
    (by omega)) (h.derivIdealSheafIterate_pow_le (h.add_memInProof (h.bLePow 2 g) (xLePow_5 h (by omega) le_rfl))
      (xLePow_5 h (by omega) (by omega)))
  h.up (h.powLeExp (h.powLeExp (h.powLeExp (h.powLeExp (h.powLeExp a))))) (by omega)

theorem jumpInProof_31 {K : ℕ → ℕ} (h : ValuationCondition K) : ChainLiftValidData (jump K) ArithmeticCondition_69 := fun G hG =>
  have L : ∀ i, Lift K^[99 ^ i] K^[99 ^ (i + 1)] := fun i => h.liftInProof_6 i fun _ => le_rfl
  Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.blocksQuot Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.hcardInl V.valuationInProof.hzeroSingle _ _
    (h.liftInProof_6 2 fun b => (h.powLeJump (by norm_num) b).trans (hG b))
    (mvPolynomialMatrix.hcardCard _ _ (L 1) (finrankFinrankPos_3 _ _ (L 0)) (impPowLePowRight V.SharpForm.towerCondition.1 (towerLeAck_2 h)))
    (HeightBounds.leadGcongr _ _ (L 1)) (HeightBounds.hGGLead _ _ (L 1))

theorem monomialLeCard {m : ℕ} (hm : 4 ≤ m) (t : ℕ) : ack m (t + 5) ≤ (ack (m + 1))^[5] t :=
  have h := valuationConditionAck hm
  xLeAck hm (arithmeticCondition_14 h (fun t => Function.id_le_iterate_of_id_le (fun s => (lt_ack_right m s).le) 4 (ack m t))
    (h.add_memInProof (h.bLePow 2 t) (xLePow_5 h (by omega) le_rfl))) (by omega)

theorem ackInProof_23 : HermiteCondition (ack 13)^[5] := by
  have h := valuationConditionAck (show 4 ≤ 12 by omega)
  have dimInProof : ∀ {F : ℕ → ℕ} {m : ℕ} (b : ℕ), m ≤ 12 → (∀ t, F t ≤ (ack m)^[5] t) → ArithmeticCondition_131 (ack 12)^[5] b 4 F :=
    fun b hm hF _ _ hx => h.up (arithmeticCondition_14 h (fun t => (hF t).trans (ackBound_41 hm 5 t)) hx) (by omega)
  have le : ∀ {t b : ℕ}, t ≤ b → t ≤ ((ack 12)^[5])^[0] b := id
  refine ⟨valuationConditionAck (by omega), fun G hG => jumpInProof_31 h G fun b =>
    (jumpLeAck_2 (by omega) (fun _ => le_rfl) b).trans
      (hG b), fun b => (jumpLeAck_7 b).trans (ackBound_41 (by omega) 5 b), fun i j k => ?_, fun g n M => ?_,
    fun i j k => ?_⟩
  · exact xLeAck (by omega) (powBoundInProof_381 h (dimInProof _ (by omega) finrankBound_8)
      (dimInProof _ (by omega) jumpLeAck_7)
      (dimInProof _ (by omega) (jumpLeAck_2 (m := 11) (by omega) (jumpLeAck_2 (by omega) jumpLeAck_7)))
      (dimInProof _ (by omega) jumpLeAck_7) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)
  · exact xLeAck (by omega) (powBoundInProof_406 h (n := 2 + 1) (h.up (le (by omega)) (by omega))
      (h.up (le (by omega)) (by omega))
      (h.add_memInProof (h.up (le (by omega)) (by omega)) (xLePow_5 h (by omega) le_rfl))) (by omega)
  · exact xLeAck (by omega) (slopeLePow h (fun _ _ _ hx hy => h.up (powBoundInProof_371 h hx hy) (by omega))
      (le (by omega))) (by omega)

theorem jumpLeAck_3 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (i b : ℕ) :
    jump^[i] G b ≤ (ack (m + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih => rw [Function.iterate_succ_apply']; exact jumpLeAck_2 (m := m + i) (by omega) ih b

theorem ackGt_9 (S : ThetaNullHeight.BirationalData) {M₃ : ℕ → ℕ → ℕ}
    (hA : LiftPositivityCondition_3 M₃) : MatrixSiegelCondition_20 (arithmeticDual_2 M₃) fun g n M d => ack 23 (g + n + M + d + 5) := fun g n => by
  have h := jumpGt_2 ackInProof_23 S hA g n
  refine ⟨h.1, fun M hM hd τ hτ L _ _ i y hy => (h.2 M hM hd τ hτ L i y hy).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))⟩
  beta_reduce
  rw [Nat.add_comm _ 5]
  exact (jumpLeAck_3 (m := 16) (by omega) (jumpLeAck_3 (m := 13) (by omega) (fun _ => le_rfl) 3) 6 _).trans
    (ackBound_8 22 5 _)

theorem powBoundInProof_1107 {H : ℕ → ℕ} (h : ValuationCondition H) {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ H (g + n)) (g n : ℕ) :
    arithmeticDual_2 M₃ g n ≤ H^[2000] (g + n) := by
  have m : ∀ {k x y : ℕ}, x ≤ H^[k] (g + n) → y ≤ H^[k] (g + n) → M₃ x y ≤ H^[k + 1 + 1] (g + n) := fun hx hy =>
    (hM _ _).trans (h.powBoundInProof_4 (h.add_memInProof hx hy))
  have hg : max g 2 ≤ H^[2] (g + n) := max_le (h.up (i := 0) (Nat.le_add_right g n) (by omega))
    (xLePow_5 h (by omega) le_rfl)
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold arithmeticDual_2 ThetaNullHeight.arithmeticInProof_12 arithmeticAbelianHeights_60 powLeAdd
  generalize max g 2 = k at hg
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact xLePow_5 h (by decide) (by omega) | apply m
    | apply powBoundInProof_478 h | apply powBoundInProof_399 h | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le

theorem ackBound_22 {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) (g n : ℕ) :
    arithmeticDual_2 M₃ g n ≤ ack 9 (g + n + 5) := by
  rw [Nat.add_comm _ 5]
  exact (xLeAck (m := 7) (by omega) (powBoundInProof_1107 (valuationConditionAck (by omega))
    (fun g n => (hM g n).trans (monomialLeCard (m := 6) (by omega) _)) g n) (by omega)).trans (ackBound_8 8 5 _)

end Arithmetic.AckermannBounds.AckWithReducibleTheory_2
