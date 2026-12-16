import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

namespace Arithmetic.AckermannBounds.PairFilterLogUpdateCommData

open Arithmetic.V.EffectiveForm

abbrev ArithmeticCondition_131 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ) : Prop := ∀ ⦃n x⦄, x ≤ H^[n] b → F x ≤ H^[n + c] b

abbrev ArithmeticCondition_173 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y⦄, x ≤ H^[n] b → y ≤ H^[n] b → F x y ≤ H^[n + c] b

abbrev ArithmeticCondition_442 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → F x y z ≤ H^[n + c] b

abbrev ArithmeticCondition_499 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z u⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → u ≤ H^[n] b → F x y z u ≤ H^[n + c] b

variable {H F : ℕ → ℕ} {b n x y m : ℕ}

theorem coordLeWithZero (hx : x ≤ m) : x - y ≤ m := (Nat.sub_le _ _).trans hx

theorem addBound_22 (hx : x ≤ m) : x / y ≤ m := (Nat.div_le_self _ _).trans hx

variable (h : ValuationCondition H)
include h

theorem xLePow_5 (hx : x ≤ 1000) (hn : 2 ≤ n) : x ≤ H^[n] b := h.up (hx.trans (h.powBoundInProof_7 b)) hn

theorem infinitePlaceLeLogHeight (c : ℕ) (hm : m ≤ H^[n] b) (hF : ∀ i, i ≤ H^[n] b → F i ≤ H^[n + c] b) :
    ∑ i ∈ Finset.range m, F i ≤ H^[n + c + 1] b := by
  have := Finset.sum_le_card_nsmul _ F _ fun i hi => hF i ((Finset.mem_range.1 hi).le.trans hm)
  rw [Finset.card_range, smul_eq_mul] at this
  exact this.trans (h.mulLeMax (h.up hm (Nat.le_add_right _ _)) le_rfl)

theorem arithmeticCondition_14 (hF : ∀ t, F t ≤ H t) : ArithmeticCondition_131 H b 1 F := fun _ _ hx => (hF _).trans (h.powBoundInProof_4 hx)

end Arithmetic.AckermannBounds.PairFilterLogUpdateCommData
