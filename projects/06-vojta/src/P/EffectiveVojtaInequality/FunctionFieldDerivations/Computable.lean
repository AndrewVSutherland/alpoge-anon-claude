import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound

namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open Arithmetic.V.EffectiveForm (jump)

namespace EffectiveFormComputableCondition

private theorem rangeEqRec (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computableGtRange_2 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [rangeEqRec]
  exact Computable.nat_rec Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.snd))).to₂

private theorem computableBaseBound {B : ℕ → ℕ} (hB : Computable B) : Computable (baseBoundImpl B) := by
  have haddImpl : ∀ m, Computable fun k : ℕ => k + m := fun m =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)
  have hpowImpl : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (haddImpl 2) (haddImpl 2)
  exact Primrec.nat_add.to_comp.comp hpowImpl ((computableGtRange_2 hB).comp (haddImpl 1))

private theorem computableArithmetic_2 (hJImpl : Arithmetic.V.EffectiveForm.ComputableJumpCondition) {G : ℕ → ℕ} (hG : Computable G)
    (n : ℕ) : Computable (jump^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hJImpl _ ih

end EffectiveFormComputableCondition

open EffectiveFormComputableCondition in
theorem computableInProof_52 : EffectiveFormComputableCondition := fun hJImpl _ hB =>
  computableArithmetic_2 hJImpl (computableBaseBound hB) 7

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
