import P.EffectiveVojtaInequality.FunctionFieldDerivations.GateEtale
import P.AbcPolynomialMethod.TowerConstants.Below

namespace Arithmetic.V.EffectiveForm
open Arithmetic.E Arithmetic.E.LamIdentityAbcStatementCondition AbcStatement

theorem ackBound_8 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem powLeAck_6 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem jumpLeAck_2 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact ackBound_8 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := powLeAck_6 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := powLeAck_6 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem jumpLeAck {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact jumpLeAck_2 (by omega) ih b

theorem towerLeAck (h y : ℕ) : tower h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (ackBound_8 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', tower]
    have h₁ := powLeAck_6 le_rfl (tower h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (tower h y)
    omega

theorem belowBaseBound (k : ℕ) : BelowInProof 6 (k + 20) 170 (baseBound constantZero blockSize k) := by
  have hy : 20 ≤ k + 20 := by omega
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → BelowInProof h (k + 20) 0 j := fun hj =>
    belowInProof (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), (constantZero (blockSize j) + 1) * (blockSize j + 1) ≤ 2 ^ 2 ^ tower 6 (k + 20 + 164) := by
    intro j hj
    have hs : BelowInProof 0 (k + 20) 30 (blockSize j) := belowBlockSize hy (small (by have := Finset.mem_range.1 hj; omega))
    have hB := (belowConstantZero (le_add_right hy) hs.isTranscendenceBasisInProof).belowInProof_5
    exact ((hB.add (small (by omega))).mul (hs.up.up.up.up.up.up.add (small (by omega)))).mono (by decide)
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have hprodImpl : BelowInProof 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show BelowInProof 6 (k + 20) 164 (2 ^ 2 ^ tower 6 (k + 20 + 164)) from le_rfl)).lamInProof_2 hsum
  exact ((((small le_rfl).belowMax (small (h := 5) le_rfl))).add hprodImpl).mono (by decide)

theorem baseBoundLeAck (k : ℕ) : baseBound constantZero blockSize k ≤ (ack 4)^[5] k := by
  refine le_trans (belowBaseBound k) (le_trans (towerLeAck 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := powLeAck_6 (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

theorem vojtaBoundLeAck (g : ℕ) : vojtaBound constantZero blockSize g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  exact (jumpLeAck baseBoundLeAck 7 g).trans (ackBound_8 11 5 g)

theorem vojtaBoundBlockSize_2 (base : ValuationConditionBaseBoundCondition) (next : LiftCardConditionCondition) (size : CardConditionCondition_4) (gate : CardConditionCondition_3) (step : ModelConditionCondition_6)
    (algebraicIndependentGtIdeal : ModelConditionCondition_8) (szpiroCount : ModelConditionCondition_4) {B blockSizeImpl : ℕ → ℕ} (maxInProof_9 : CardCondition_5 B) (pass : BlockSizeCardCondition blockSizeImpl) :
    ChainLiftValidData (vojtaBound B blockSizeImpl) ArithmeticAllDegreesFormCondition_8 := by
  obtain ⟨h₀, hc⟩ := base B blockSizeImpl maxInProof_9 pass
  unfold vojtaBound
  generalize baseBound B blockSizeImpl = G at h₀ hc
  have mid : ∀ i j, ClosedConditionDimCondition j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨h₀.valuationConditionEffectiveForm i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : MvPolynomialCardCondition_22 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : NumberFieldCardCondition_2 (jump^[4] G) := next _ _ (ClosedConditionDimCondition.lift (i := 0) ⟨h₀, h₀.jumpLeRoot 1 3⟩)
  exact fun _ hG => szpiroCount _ _ ⟨h₀.valuationConditionEffectiveForm 6, fun b => ((mid 6 1).2 b).trans (hG b)⟩
    (fun _ h => size _ _ ⟨h₀, fun b => (h₀.jumpLeRoot 3 3 b).trans (h b)⟩)
    fun _ h => algebraicIndependentGtIdeal _ _ ⟨h₀.valuationConditionEffectiveForm 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end Arithmetic.V.EffectiveForm
