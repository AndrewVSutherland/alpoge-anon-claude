module
public import P.SzpiroConjecture.ExplicitConstants.Computable
public import P.SzpiroConjecture.ExplicitConstants.CoeffLeadingCoeffNeZero
public import P.SzpiroConjecture.ExplicitConstants.EvalBound
public import P.SzpiroConjecture.ExplicitConstants.AbsOfNonnegCoeff
public import P.SzpiroConjecture.ExplicitConstants.EqZeroOrPosLog
public import P.SzpiroConjecture.ExplicitConstants.UnfoldLog

@[expose] public section

namespace Corollaries.DivisorsPowLogLeSelfTheory

open AbcStatement

private theorem kBound_7 {ε : ℝ} {K : ℕ} (hK : NaturalInequalityAt ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hK 1 1 2 one_pos one_pos (by simp) rfl
    norm_num at this
  · exact_mod_cast h

theorem logInProof_134 {K : ℕ} (hK : NaturalInequalityAt (1 / (((23 : ℕ) : ℝ) + 1)) K) :
    LogRangeCondition_2 (84 + 24 * Nat.log 2 K) :=
  eqZeroOrPosLog K
    (corollariesInProof_282 (by positivity) (kBound_7 hK) hK)

theorem logInProof_122 (hG : FactorialLogCondition_2) {e K : ℕ}
    (hK : NaturalInequalityAt (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K) :
    PolynomialNatDegreeCondition_18 (e + 2) (logInProof_57 K (e + 2)) :=
  absOfNonnegCoeff hG coeffLeadingCoeffNeZero evalBoundInProof_13 e K
    (factorialCondition_3 (by positivity) hK)

theorem primeConditionLog (hτ : DivisorsCardCondition_5) {K : ℕ}
    (hK : NaturalInequalityAt (1 / (((1 : ℕ) : ℝ) + 1)) K) : PrimeCondition_31 (logInProof_55 K) :=
  unfoldLog_2 hτ K (corollariesInProof_140 (by positivity) hK)

theorem evalBoundUnfoldLog (hG : FactorialLogCondition_2) (hCompInProof_9 : LogCondition_19)
    (hτ : DivisorsCardCondition_5) {K : ℕ → ℕ} (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) :
    LogPrimeConditionCondition K :=
  eqZeroOrPosOnePos_2 hG coeffLeadingCoeffNeZero evalBoundInProof_13
    absOfNonnegCoeff eqZeroOrPosLog hCompInProof_9 hτ
    unfoldLog_2 hK

end Corollaries.DivisorsPowLogLeSelfTheory
