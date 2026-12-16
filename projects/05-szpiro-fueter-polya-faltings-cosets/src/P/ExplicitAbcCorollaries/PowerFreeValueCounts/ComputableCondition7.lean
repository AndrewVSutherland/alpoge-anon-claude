module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

private theorem primrecInProof : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrecGt_21 :
    Primrec fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_18 x.1 x.2.1 x.2.2 :=
  primrecInProof.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

private theorem primrecGt_31 :
    Primrec fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_20 x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 40)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 2))
          (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 4) primrecGt_21))
    (Primrec.const 4)).of_eq fun _ => rfl

theorem computableCondition_35 : ComputableCondition_68 :=
  primrecGt_31.to_comp

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
