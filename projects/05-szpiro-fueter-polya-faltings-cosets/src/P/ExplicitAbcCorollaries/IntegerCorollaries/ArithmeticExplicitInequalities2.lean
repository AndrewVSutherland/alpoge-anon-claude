module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition4
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PowStrictBound

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

theorem hKNaturalInequalityAt {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) (h₁ : PrimeConditionCondition_11)
    (h₂ : NcardLogCondition) (h₃ : NaturalInequalityAtCondition_5) (h : NaturalInequalityAtPrimeCondition_2) :
    PrimeConditionNcardCondition (arithmeticExplicitInequalities_14 K) := by
  intro j x hx
  have hK' : NaturalInequalityAt (1 / (5 * ((j : ℝ) + 1))) (K (5 * j + 4)) := by
    have h' := hK (5 * j + 4)
    have he : (1 : ℝ) / (((5 * j + 4 : ℕ) : ℝ) + 1) = 1 / (5 * ((j : ℝ) + 1)) := by
      push_cast
      ring
    rwa [he] at h'
  exact h h₁ h₂ h₃ j (K (5 * j + 4)) x hK' hx

theorem arithmeticExplicitInequalities_43 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K)
    (h : ArithmeticExplicitInequalities_3) : ArithmeticExplicitInequalities (arithmeticExplicitInequalities_21 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact h (K 9) (corollariesInProof_174 (by norm_num) h')

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
