module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

private theorem primrecGt_16 :
    Primrec fun p : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_16 p.1 p.2.1 p.2.2 := by
  unfold arithmeticExplicitInequalities_16
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hκ : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hC : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have h4 : Primrec fun p : ℕ × ℕ × ℕ => 4 * p.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) hκ
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hk h4) hC) (Primrec.const 8)

theorem computableCondition_90 : ComputableCondition_118 :=
  primrecGt_16.to_comp

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
