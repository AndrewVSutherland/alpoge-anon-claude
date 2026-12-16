import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableGt
import P.AbcPolynomialMethod.TowerConstants.PrimrecNatIterate
import P.AbcPolynomialMethod.TowerConstants.AbcStatementTower3
import P.AbcPolynomialMethod.AbcOverRationals.LogNatCastNonnegLogarithmicRadical

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

def abcStatementTower_8 (n : ℕ) : ℕ := AbcStatement.tower 3 (36 * n + 180)

def abcStatementTower_4 (q t : ℕ) : ℕ := AbcStatement.tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

theorem arithmeticInProof_348 : NaturalInequalityAtCondition abcStatementTower_8 := fun n => Arithmetic.leRflNaturalAbcWithCoarseTower n

theorem arithmeticVariants_26 : ArithmeticCondition_44 abcStatementTower_4 := fun _ t hq =>
  Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition.abcStatementTower_7 hq 1 t

private theorem primrecInProof : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computableInProof_86 : Computable abcStatementTower_8 :=
  (primrecNatIterate.comp (Computable.const 3)
    (Primrec.to_comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
      (Primrec.const 180)))).of_eq fun _ => rfl

theorem computableInProof_40 : Computable₂ abcStatementTower_4 := by
  have hp : Primrec₂ fun q t : ℕ => 4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 50)
        (primrecInProof.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 6)) (Primrec.const 2)))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))
  exact (primrecNatIterate.comp (Computable.const 3) hp.to_comp).of_eq fun _ => rfl

theorem explicitAbcConsequences :
    SquarefreeGapMomentRate (factorialInProof_60 abcStatementTower_4) ∧ IocCondition (factorialInProof_71 abcStatementTower_4) ∧
      PrimeConditionNcardCondition (arithmeticExplicitInequalities_14 abcStatementTower_8) ∧ ArithmeticExplicitInequalities (arithmeticExplicitInequalities_21 abcStatementTower_8) ∧
      PrimeConditionCondition_13 (arithmeticExplicitInequalities_29 abcStatementTower_8) ∧
      NatAbsLogCondition (arithmeticExplicitInequalities_8 (abcStatementTower_8 0)) ∧
      NatAbsCondition_3 (arithmeticExplicitInequalities_10 (abcStatementTower_8 0)) ∧ CastRingHomSeparableCondition_15 (arithmeticExplicitInequalities_13 abcStatementTower_4) ∧
      CardCondition_25 (rangeInProof_20 abcStatementTower_8) ∧
      NonWallSunSunBound 10 (nonWallSunSunThreshold (abcStatementTower_8 63)) :=
  iocConditionCardCondition arithmeticInProof_348 arithmeticVariants_26

theorem computableGt_131 :
    Computable₂ (squarefreeGapRate (factorialInProof_60 abcStatementTower_4)) ∧ Computable₂ (factorialInProof_71 abcStatementTower_4) ∧
      Computable (arithmeticExplicitInequalities_14 abcStatementTower_8) ∧ Computable (arithmeticExplicitInequalities_8 (abcStatementTower_8 0)) ∧
      Computable₂ (arithmeticExplicitInequalities_10 (abcStatementTower_8 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_13 abcStatementTower_4 x.1 x.2.1 x.2.2) ∧
      Computable (rangeInProof_20 abcStatementTower_8) ∧ Computable nonWallSunSunThreshold :=
  computableGt_71 computableInProof_86 computableInProof_40

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
