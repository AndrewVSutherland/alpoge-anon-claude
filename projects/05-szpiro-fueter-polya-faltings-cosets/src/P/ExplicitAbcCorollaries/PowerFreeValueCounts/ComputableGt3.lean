module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticConditionCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition2
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscrCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableGt

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem natDegreeInProof_19 (hF : ArithmeticExplicitInequalities_11) (hB : ArithmeticExplicitInequalities_8) (hS : MinDiscrCondition) {T : ℕ → ℕ → ℕ}
    (hT : ArithmeticCondition_44 T) : PowerFreeCountPowerSaving (minDiscr_4 T) (arithmeticExplicitInequalities_12 T) := by
  intro f H k hsep hr hH hk X
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact hF arithmeticExplicitInequalities_20 minDiscr_3 hB hS f H k _ hsep hr hH hk hA X

theorem computableGt_72 (hF : ComputableCondition_77) (hM : ComputableCondition_86)
    {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_4 T x.1 x.2.1 x.2.2) ∧ Computable₂ (arithmeticExplicitInequalities_5 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => minDiscr_4 T x.1 x.2.1 x.2.2) ∧ Computable (arithmeticExplicitInequalities_12 T) :=
  ⟨(computableGt_49 hT).1, (hM T hT).1, hF T hT, (hM T hT).2⟩

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
