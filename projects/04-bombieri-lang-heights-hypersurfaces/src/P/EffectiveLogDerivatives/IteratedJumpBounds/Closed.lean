module
public import P.ArithmeticVariants.EtaleCoordinateSystems.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.EffectiveForm

namespace ValuationConditionJumpCondition_2

private theorem hGLe {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : G b ≤ lLeSubring G b := by
  simpa [lLeSubring] using hG.jumpLeRoot 0 (4 * b + 8) b

private theorem monotoneInProof_91 {G : ℕ → ℕ} (hG : ValuationCondition G) : Monotone (lLeSubring G) := by
  intro b b' hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  calc jump^[4 * b + 8] G b ≤ jump^[4 * b + 8] G (b + k) := (hG.valuationConditionEffectiveForm _).1 hb
    _ ≤ jump^[4 * b + 8 + 4 * k] G (b + k) := hG.jumpLeRoot _ _ _
    _ = lLeSubring G (b + k) := by rw [lLeSubring, show 4 * b + 8 + 4 * k = 4 * (b + k) + 8 by ring]

private theorem valuationCondition_89 {G : ℕ → ℕ} (hG : ValuationCondition G) : ValuationCondition (lLeSubring G) :=
  ⟨monotoneInProof_91 hG, fun b => (hG.2 b).trans (hGLe hG b)⟩

private theorem jumpBound_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {s b : ℕ} (hsbImpl : s ≤ b) :
    (jump^[4 * s + 4] G)^[3] b ≤ lLeSubring G b := by
  have hH := hG.valuationConditionEffectiveForm (4 * s + 4)
  calc (jump^[4 * s + 4] G)^[3] b ≤ jump (jump^[4 * s + 4] G) b :=
        hH.powLeJump_2 (le_trans (by omega) (hH.addLeMax 99 b))
    _ = jump^[4 * s + 5] G b := by rw [← Function.iterate_succ_apply' jump]
    _ ≤ jump^[4 * s + 5 + (4 * (b - s) + 3)] G b := hG.jumpLeRoot _ _ _
    _ = lLeSubring G b := by rw [lLeSubring, show 4 * s + 5 + (4 * (b - s) + 3) = 4 * b + 8 by omega]

end ValuationConditionJumpCondition_2

open ValuationConditionJumpCondition_2 in
theorem closedInProof_5 : ValuationConditionJumpCondition_2 := by
  intro primesCondition_5 G hG
  refine ⟨valuationCondition_89 hG, hGLe hG, fun htargetInProof_2 G' hG' => ?_⟩
  intro X E Φ g J _ hTypeInProof_9 powLePowRight_3
  have hs : X.s ≤ g := by have := hTypeInProof_9.1.card_le; omega
  refine htargetInProof_2 X.s X E Φ g J le_rfl ?_ powLePowRight_3
  refine primesCondition_5 (jump^[4 * X.s + 4] G) G' X g g 0 J (hG.valuationConditionEffectiveForm _) le_rfl (by simp) (fun b hb => ?_) hTypeInProof_9
  exact (jumpBound_6 hG (hs.trans hb)).trans (hG' b)

end Arithmetic.V.EffectiveLogDerivatives
