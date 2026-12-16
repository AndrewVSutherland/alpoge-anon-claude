import P.EffectiveVojtaInequality.UltrafilterFrames.Local
import P.EffectiveLogDerivatives.AckermannBounds.VojtaBoundBlockSize

namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.E Arithmetic.V.EffectiveForm

def finrankBound_6 : ℕ → ℕ := jump^[9] fun b => ack (4 * b + 21) (b + 5)

theorem computableFinrankBound (h : ComputableJumpCondition) : Computable finrankBound_6 := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (jump^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact all 9

theorem jumpLeAck_6 (b : ℕ) : lLeSubring (jump^[4] (jump^[4] (baseBound constantZero blockSize))) b ≤ ack (4 * b + 21) (b + 5) := by
  rw [lLeSubring, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine ((jumpLeAck baseBoundLeAck _ b).trans (ackBound_8 _ 5 b)).trans (ack_le_ack ?_ ?_) <;> omega

theorem finrankBound_33 (k : DualDualConditionExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (base : ValuationConditionBaseBoundCondition) (existsLift : CardConditionCondition_18)
    (maxInProof_9 : CardCondition_5 constantZero) (pass : BlockSizeCardCondition blockSize) : ArithmeticCondition_20 finrankBound_6 := by
  obtain ⟨h₀, hc⟩ := base constantZero blockSize maxInProof_9 pass
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  have hA := jumpLeAck_6
  have mono : Monotone fun b => ack (4 * b + 21) (b + 5) := fun _ _ h => ack_le_ack (by omega) (by omega)
  rw [finrankBound_6, nine]
  generalize baseBound constantZero blockSize = G at h₀ hc hA
  have polyInProof_5 : ChainLiftValidData (jump^[4] G) SectionsConesFramesSeparatesData := fun _ h => existsLift _ _ ⟨h₀, h⟩ hc
  have loc := jumpLocal k s (h₀.valuationConditionEffectiveForm 4) (arithmeticInProof_93 polyInProof_5)
  have h₈ := (h₀.valuationConditionEffectiveForm 4).valuationConditionEffectiveForm 4
  obtain ⟨hC, hle, -⟩ := t.lLeSubring s.mono _ h₈
  have good : ValuationCondition fun b => ack (4 * b + 21) (b + 5) := ⟨mono, fun b => (hC.2 b).trans (hA b)⟩
  have free := stepValuationConditionGt k s t h₈ loc _ hA
  replace loc : ChainLiftValidData (fun b => ack (4 * b + 21) (b + 5)) LocalImpl :=
    fun _ h => loc _ fun b => ((hle b).trans (hA b)).trans (h b)
  exact hyperbolicGtAck k t ((good.valuationConditionEffectiveForm _).valuationConditionEffectiveForm _) (jumpInProof_4 (good.valuationConditionEffectiveForm _) (jumpInProof_4 good loc _) _)
    (jumpInProof_26 k s t (good.valuationConditionEffectiveForm _) (jumpInProof_4 good loc _) (jumpInProof_11 k s t good loc free))

end Arithmetic.V.EffectiveLogDerivatives
