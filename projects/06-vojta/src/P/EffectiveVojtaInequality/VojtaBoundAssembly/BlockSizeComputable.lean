module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm

namespace BlockSizeComputableCondition_3

private theorem rangeEqRec_3 (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computableGtRange_7 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [rangeEqRec_3]
  have hstepImpl : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + h p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (hh.comp (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec Computable.id (Computable.const 0) hstepImpl

private theorem computableBaseBound {B blockSizeImpl : ℕ → ℕ} (hB : Computable B) (hs : Computable blockSizeImpl) :
    Computable (baseBound B blockSizeImpl) := by
  have hp : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have ht : Computable fun j => (B (blockSizeImpl j) + 1) * (blockSizeImpl j + 1) :=
    Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp (hB.comp hs) (Computable.const 1))
      (Primrec.nat_add.to_comp.comp hs (Computable.const 1))
  exact Primrec.nat_add.to_comp.comp hp
    ((computableGtRange_7 ht).comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)))

private theorem computableGtPow_3 (hj : ComputableJumpCondition) {G : ℕ → ℕ} (hG : Computable G) (n : ℕ) :
    Computable (jump^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hj _ ih

end BlockSizeComputableCondition_3

open BlockSizeComputableCondition_3 in
theorem blockSizeComputable : BlockSizeComputableCondition_3 := by
  intro hj B blockSizeImpl hB hs hallImpl
  have hvImpl : Computable (vojtaBound B blockSizeImpl) := computableGtPow_3 hj (computableBaseBound hB hs) 7
  exact ⟨hvImpl, vojtaBound B blockSizeImpl, atSum (vojtaBound B blockSizeImpl), hvImpl,
    hvImpl.comp₂ Primrec.nat_add.to_comp, hallImpl.2.1⟩

end Arithmetic.V.EffectiveForm
