module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition2

@[expose] public section

namespace Corollaries

private theorem primrecGtPow_4 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computableGtAdd_3 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computablePrimrec_3 : ComputableCondition_99 := by
  intro C hC
  have hCm : Computable fun n : ℕ => C (4 * n + 5) := hC.comp (computableGtAdd_3 4 5)
  have cardCondition_61 : Computable fun n : ℕ => 3 * C (4 * n + 5) + 14 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 3) hCm)
      (Computable.const 14)
  have hComputableIdentity : Computable fun n : ℕ => 3 ^ (3 * C (4 * n + 5) + 14) :=
    primrecGtPow_4.to_comp.comp (Computable.const 3) cardCondition_61
  have hComputableIdentity_2 : Computable fun n : ℕ => (12 * n + 18) ^ 2 :=
    primrecGtPow_4.to_comp.comp (computableGtAdd_3 12 18) (Computable.const 2)
  exact Primrec.nat_mul.to_comp.comp hComputableIdentity hComputableIdentity_2

end Corollaries
