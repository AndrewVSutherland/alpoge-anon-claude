import P.SzpiroConjecture.TamagawaNumbers.HcoverHsing2
import P.SzpiroConjecture.MinimalDiscriminants.Corollaries
import P.SzpiroConjecture.ExplicitConstants.IntegerConstant

namespace Arithmetic.SubTranscendentalCondition.IntermediateFieldAdjoinCondition_5

open AbcStatement Corollaries Corollaries.ConductorCount  Real

theorem h2Prime_4 : NaturalInequalityAtWeierstrass_5 :=
  corollariesInProof_209 h2Prime_3 primeHsuppH2Prime

theorem h2Prime_5 : NaturalInequalityAtWeierstrass_4 :=
  corollariesInProof_242 h2Prime_3 h2Prime_2

theorem szpiroConjectureSharpOverRationals (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (B : ℝ) (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (ConductorCount.conductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ faltingsHeightInt W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  subst hB
  refine h2Prime_4 _ _ (by positivity) ?_ ?_ (Arithmetic.ExplicitConstantsForm.naturalInequalityAtIntegerConstant (n + 5)) W hΔ hW _ rfl
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ tower 2 (12 * (n + 5) + 90))

end Arithmetic.SubTranscendentalCondition.IntermediateFieldAdjoinCondition_5
