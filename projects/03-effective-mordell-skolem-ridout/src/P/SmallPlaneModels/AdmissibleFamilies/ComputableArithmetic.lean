module
public import P.SmallPlaneModels.SectionLatticeNorms.MulLePow

@[expose] public section

namespace Arithmetic.V.EffectiveForm.ValuationCondition
variable {G : ℕ → ℕ} (h : ValuationCondition G) {i k l n b x : ℕ}
include h

theorem xLeEffectiveForm_2 (hx : x ≤ EffectiveForm.jump^[k] G b) (existsDenCast : k ≤ l) : x ≤ EffectiveForm.jump^[l] G b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le existsDenCast
  exact hx.trans (h.jumpLeRoot k j b)

theorem xLeEffectiveForm_4 (existsDenCast : k ≤ l) (hx : x ≤ EffectiveForm.jump^[k] G ((EffectiveForm.jump^[l] G)^[i] b)) : x ≤ (EffectiveForm.jump^[l] G)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.xLeEffectiveForm_2 hx existsDenCast

theorem xLeEffectiveForm (hn : n ≤ 10 ^ 9) (hx : x ≤ G^[n] b) : x ≤ EffectiveForm.jump G b :=
  hx.trans (h.powLeJump_2 (hn.trans (h.up (h.powBoundInProof_54 b) (by norm_num))))

theorem xLeEffectiveForm_3 (hn : n ≤ 10 ^ 9) (hx : x ≤ (EffectiveForm.jump^[k] G)^[n] b) : x ≤ EffectiveForm.jump^[k + 1] G b := by
  rw [Function.iterate_succ_apply']
  exact (h.valuationConditionEffectiveForm k).xLeEffectiveForm hn hx

theorem xLeEffectiveForm_5 (k : ℕ) (hx : x ≤ b) : x ≤ EffectiveForm.jump^[k] G b := hx.trans ((h.valuationConditionEffectiveForm k).valuationStrictBound_2 b).le

end Arithmetic.V.EffectiveForm.ValuationCondition

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm

theorem computableJump_3 {G : ℕ → ℕ} (hG : Computable G) : Computable (jump G) := by
  have hitImpl : ∀ {n x : ℕ → ℕ}, Computable n → Computable x → Computable fun b => G^[n b] (x b) := by
    intro n x hn hx
    refine (Computable.nat_rec hn hx (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => ?_
    induction n b with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]
  exact hitImpl (hitImpl (Computable.const 99) Computable.id) Computable.id

theorem computableArithmetic {G : ℕ → ℕ} (hG : Computable G) (k : ℕ) : Computable (jump^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact computableJump_3 ih

end Arithmetic.CurveReduction
