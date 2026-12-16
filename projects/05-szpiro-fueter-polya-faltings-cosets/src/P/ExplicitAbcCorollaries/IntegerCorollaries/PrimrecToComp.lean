module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition3
public import Mathlib.Computability.Primrec.Basic

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace ComputableCondition_116

theorem primrecInProof_7 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrecInProof_69 : Primrec nonWallSunSunThreshold := by
  unfold nonWallSunSunThreshold arithmeticExplicitInequalities_35 arithmeticExplicitInequalities_28
  have hsq : Primrec fun k : ℕ => (3600 * k) ^ 2 :=
    primrecInProof_7.comp (Primrec.nat_mul.comp (Primrec.const 3600) Primrec.id) (Primrec.const 2)
  have hexpImpl : Primrec fun k : ℕ => 27 * (48 * (3600 * k) ^ 2 + 101) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 27)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 48) hsq) (Primrec.const 101)))
      (Primrec.const 2)
  exact primrecInProof_7.comp (Primrec.const 2) hexpImpl

end ComputableCondition_116

open ComputableCondition_116 in
public theorem primrecToComp_2 : ComputableCondition_116 :=
  primrecInProof_69.to_comp

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
