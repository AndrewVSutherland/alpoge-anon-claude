import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableGt2
import P.AbcPolynomialMethod.TowerConstants.AbcStatementTower

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem arithmeticVariants_34 : CastRingHomSeparableCondition_3 (arithmeticExplicitInequalities_4 abcStatementTower_4) :=
  arithmeticExplicitInequalities_32 arithmeticVariants_26

theorem arithmeticVariants_18 : CastRingHomSeparableCondition_8 (arithmeticExplicitInequalities_5 abcStatementTower_4) :=
  arithmeticExplicitInequalities_39 arithmeticVariants_26

theorem powerFreeValues_powerSaving : PowerFreeCountPowerSaving (minDiscr_4 abcStatementTower_4) (arithmeticExplicitInequalities_12 abcStatementTower_4) :=
  posUnfoldIocCondition arithmeticVariants_26

theorem infinite_prime_squarefree_eval {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : LocallySquarefreeOnUnits f) : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  primeSquarefree_3 arithmeticVariants_26 hsep hr hl

theorem computableGt_53 :
    Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_4 abcStatementTower_4 x.1 x.2.1 x.2.2) ∧
      Computable₂ (arithmeticExplicitInequalities_5 abcStatementTower_4) ∧
      Computable (fun x : ℕ × ℕ × ℕ => minDiscr_4 abcStatementTower_4 x.1 x.2.1 x.2.2) ∧
      Computable (arithmeticExplicitInequalities_12 abcStatementTower_4) :=
  computableGt_104 computableInProof_40

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
