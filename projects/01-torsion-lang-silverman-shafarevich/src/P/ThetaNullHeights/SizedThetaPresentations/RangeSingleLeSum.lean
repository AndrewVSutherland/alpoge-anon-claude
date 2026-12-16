module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.GateEtale

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra

theorem powLePowRightTwoPos_4 {g M s s' : ℕ} (hs : s ≤ s') (h : MatrixSiegelCondition_26 g M s) : MatrixSiegelCondition_26 g M s' := by
  have hb : ∀ {ι D : Type} {H : Set D} {F : ι → D → ℂ}, SubringMulVecCondition s H F → SubringMulVecCondition s' H F :=
    fun ⟨P, hP, hB, hvImpl⟩ => ⟨P, hP, ⟨hB.1.trans hs, hB.2.trans (Nat.pow_le_pow_right two_pos hs)⟩, hvImpl⟩
  exact ⟨fun a f => hb (h.1 a f), fun f f' => hb (h.2.1 f f'), fun E f => hb (h.2.2.1 E f),
    fun f c => hb (h.2.2.2 f c)⟩

theorem valuationConditionGtRange (hT : BallEtaleSizedIteratesData) (R : ℕ → ℕ) :
    ValuationCondition fun b => jumpInProof_3 b + ∑ j ∈ Finset.range (b + 1), R j := by
  refine ⟨fun a b hab => Nat.add_le_add (hT.2.1.1 hab) ?_, fun b => (hT.2.1.2 b).trans (Nat.le_add_right _ _)⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem computableJumpRange (hT : BallEtaleSizedIteratesData) (hJImpl : ComputableJumpCondition) {R : ℕ → ℕ} (hR : Computable R) :
    Computable (jumpRange R) := by
  have hsum : Computable fun b => ∑ j ∈ Finset.range (b + 1), R j := by
    have h := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => R 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + R (p.1 + 1)) Computable.id (Computable.const _)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hR.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
    refine h.of_eq fun b => ?_
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ← ih]
  have h₀ : Computable fun b => jumpInProof_3 b + ∑ j ∈ Finset.range (b + 1), R j :=
    Primrec.nat_add.to_comp.comp hT.2.2.1 hsum
  rw [jumpRange, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  exact hJImpl _ (hJImpl _ (hJImpl _ h₀))

theorem rangeSingleLeSum (hT : BallEtaleSizedIteratesData) (hJImpl : ComputableJumpCondition) (hfieldImpl : SubfieldClosureCondition)
    (hfunImpl : LiftPairCondition_2) (hpres : LiftPairCondition) (pairInProof_27 : LiftPairCondition_4) (hcone : LiftPairCondition_5) (hvan : LiftCondition_156)
    (hfam : LiftConeConditionCondition_3) (hsecImpl : LiftConeConditionCondition_2) (computableInProof_145 : ConeConeCondition) (hbelow : LiftConeConditionCondition_4) : JumpRangeComputableCondition := by
  intro M₁ M₂ R hL hR
  refine ⟨?_, computableJumpRange hT hJImpl⟩
  have h₀ := valuationConditionGtRange hT R
  have hR₀ : ∀ j, R j ≤ (fun b => jumpInProof_3 b + ∑ i ∈ Finset.range (b + 1), R i) j := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Nat.le_add_left _ _)
  have hT₀ : ∀ j, jumpInProof_3 j ≤ (fun b => jumpInProof_3 b + ∑ i ∈ Finset.range (b + 1), R i) j := fun _ =>
    Nat.le_add_right _ _
  unfold jumpRange
  generalize (fun b => jumpInProof_3 b + ∑ i ∈ Finset.range (b + 1), R i) = G₀ at h₀ hR₀ hT₀ ⊢
  have hH := h₀.jumpImpl
  have tendstoGtCoeff : ∀ G', (∀ b, G₀ b ≤ G' b) → ArithmeticAbelianHeightsCondition_8 G' := fun G' h => hT.2.2.2.2 G' fun b => (hT₀ b).trans (h b)
  have tt : ChainLiftValidData (jump G₀)^[99 ^ 0] ArithmeticAbelianHeightsCondition_8 := fun G' h => tendstoGtCoeff G' fun b => (h₀.xLeJump b).trans (by simpa using h b)
  have va : ChainLiftValidData (jump G₀)^[99 ^ 0] LinearOrderFamCondition :=
    fun G' h => hvan _ G' ⟨h₀, fun b => by simpa using h b⟩ (tendstoGtCoeff _ fun _ => le_rfl)
  have fa := hH.liftInProof_3 0 fun _ h => hfam _ _ h (tt.at hH 0) (va.at hH 0)
  have pa := hH.liftInProof_3 0 fun _ h => pairInProof_27 _ _ h (tt.at hH 0)
  have fn := hH.liftInProof_3 1 fun _ h => hfunImpl _ _ h
  have pr := hH.liftInProof_3 1 fun _ h => hpres hfieldImpl _ _ h (tt.at hH 1)
  have co := hH.liftInProof_3 1 fun _ h => hcone _ _ h (tt.at hH 1) (pa.at hH 1)
  have starIdentity_2 := hH.liftInProof_3 1 fun _ h => hsecImpl _ _ h (tt.at hH 1) (fa.at hH 1)
  have hle : ∀ b, G₀ b ≤ (jump G₀)^[99 ^ 2] b := fun b => by
    have h := hH.powLeSize (i := 1) (j := 99 ^ 2) (b := b) (b' := b) (by norm_num) le_rfl
    rw [Function.iterate_one] at h
    exact (h₀.xLeJump b).trans h
  have re : ArithmeticAbelianHeightsCondition_68 M₂ (jump G₀)^[99 ^ 2] := fun g =>
    ⟨(hR g).1, fun M hM hd => powLePowRightTwoPos_4 ((hR₀ _).trans (hle _)) ((hR g).2 M hM hd)⟩
  have li : Lift (jump G₀)^[99 ^ 2] (jump^[3] G₀) := hH.liftInProof_6 2 fun b =>
    (hH.powLeJump (i := 3) (by norm_num) b).trans
      (by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h₀.jumpLeRoot 2 1 b)
  exact hbelow computableInProof_145 M₁ M₂ _ _ li hL re (fn.at hH 2) (pr.at hH 2) (co.at hH 2) (starIdentity_2.at hH 2)

end Arithmetic.AbelianHeights.SizedThetaPresentations
