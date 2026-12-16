module
public import P.AbcPolynomialMethod.TowerConstants.ComputableAbcStatementCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

private theorem primrecGtPow_3 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem abcStatementEqPow_2 (m n : ℕ) : AbcStatement.tower m n = (fun y : ℕ => 2 ^ y)^[m] n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem primrecNatIterate : ComputableAbcStatementCondition := by
  have h : Primrec fun p : ℕ × ℕ => (fun y : ℕ => 2 ^ y)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (primrecGtPow_3.comp (Primrec.const 2) Primrec.snd).to₂
  have h₂ : Primrec₂ AbcStatement.tower := h.of_eq fun p => (abcStatementEqPow_2 p.1 p.2).symm
  exact h₂.to_comp

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
