import P.NumberFieldHouses.IdealNormBounds.TowerCondition
import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic Arithmetic.modularFormCard

theorem primrecUnpaired : PrimrecCondition := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem coeffIdentityPrimrec : PrimcodableComputableCondition := fun _ _ _ _ hf hg =>
  ⟨coeffIdentity hf hg, coeffMemW hf hg, computableGtPow hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

theorem keyRec : PrimcodableComputableCondition_2 := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _

theorem keyTower : ComputableTowerCondition := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = towerImpl m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (keyRec (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (computableGtPow (computableGtC 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _

end Arithmetic.E.PosMatrixSubData
