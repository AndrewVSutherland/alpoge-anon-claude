import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveVojtaInequality.RestrictionOfScalars.KeyTower
import P.EffectiveVojtaInequality.RestrictionOfScalars.CoeffIdentityComputable

namespace Arithmetic.CurveReduction.EffectiveFormImpl
open Arithmetic.V.EffectiveForm

private theorem computableGtRange_2 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem computableBaseBound : Computable (baseBound E.constantZero blockSize) := by
  have hB : Computable E.constantZero := E.PosMatrixSubData.arithmeticInProof_105.2 _ _ E.ConstantFamily.ncardCard_2 E.PosMatrixSubData.arithmeticInProof_105.1
  have hs : Computable blockSize := E.PosMatrixSubData.coeffIdentityComputable E.PosMatrixSubData.primrecUnpaired E.PosMatrixSubData.coeffIdentityPrimrec
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (E.constantZero (blockSize j) + 1) * (blockSize j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2)) ((computableGtRange_2 term).comp (add 1))

end Arithmetic.CurveReduction.EffectiveFormImpl
