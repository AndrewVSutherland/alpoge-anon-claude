module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition3
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PowStrictBound

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

theorem fibCondition_3 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K)
    (fullCondition_67 : NaturalRadicalCondition_2) (fibInProof : FibPrimeFactorsCondition) (formHeightCoeff : PrimeFactorsNcardCondition)
    (computableCondition_148 : SqrtFibCondition)
    (coeToRingHomInProof_2 : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → PrimeFibCondition p n →
      ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p))
    (h₁ : FibConditionCondition_2) (h₂ : FibConditionNcardConditionCondition)
    (h₃ : NcardConditionFibCondition) :
    NonWallSunSunBound 10 (nonWallSunSunThreshold (K 63)) := by
  have hε : (1 : ℝ) / (((63 : ℕ) : ℝ) + 1) = 1 / 64 := by norm_num
  have hB := fibCondition_4 (by positivity) (hK 63)
  rw [hε] at hB
  exact h₃ _ (h₂ _ (h₁ fullCondition_67 _ hB) fibInProof formHeightCoeff computableCondition_148) coeToRingHomInProof_2 computableCondition_148

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
