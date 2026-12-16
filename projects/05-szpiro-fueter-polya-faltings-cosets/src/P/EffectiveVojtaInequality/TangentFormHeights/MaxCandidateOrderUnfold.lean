import P.EffectiveVojtaInequality.TangentFormHeights.DualConditionOrderOneCenters

namespace Arithmetic.TangentFormHeights.PrimeCharPCondition
open Arithmetic.TangentFormHeights

private theorem nBound_22 (e : ℕ → ℕ) (n : ℕ) : n ≤ matrixEqFinitePlace e n := by
  unfold matrixEqFinitePlace
  omega

private theorem mvPolynomialBound_27 (e : ℕ → ℕ) (U j : ℕ) : mvPolynomialInProof_105 e U j ≤ mvPolynomialInProof_105 e U (j + 1) := by
  unfold mvPolynomialInProof_105
  rw [Function.iterate_succ_apply']
  exact nBound_22 e _

private theorem monotoneMvPolynomial_12 (e : ℕ → ℕ) (U : ℕ) : Monotone (mvPolynomialInProof_105 e U) :=
  monotone_nat_of_le_succ (mvPolynomialBound_27 e U)

private theorem uLeMvPolynomial_2 (e : ℕ → ℕ) (U j : ℕ) : U ≤ mvPolynomialInProof_105 e U j := by
  have h := monotoneMvPolynomial_12 e U (Nat.zero_le j)
  simpa [mvPolynomialInProof_105] using h

private theorem unfoldPowLePowLeftLe_5 {a b : ℕ} (h : a ≤ b) : factorialMvPolynomial a ≤ factorialMvPolynomial b := by
  unfold factorialMvPolynomial
  calc (a + 2) ^ (2 * (a + 2) ^ 2) ≤ (b + 2) ^ (2 * (a + 2) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (2 * (b + 2) ^ 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem matrixLeLift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d j : ℕ) (hj : j ≤ factorialMvPolynomial_2 n) :
    B (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j) d ≤ lift e B n d := by
  unfold lift rangeSup_4
  exact Finset.le_sup (f := fun j => B (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) j) d) (Finset.mem_range.2 (by omega))

private theorem addBound_484 (n : ℕ) : n + 3 ≤ factorialMvPolynomial_2 n := by
  unfold factorialMvPolynomial_2
  omega

theorem maxCandidateOrderUnfold : CardMaxCandidateOrderCondition :=
  ⟨uLeMvPolynomial_2, fun e U _ _ h => monotoneMvPolynomial_12 e U h, fun _ _ h => unfoldPowLePowLeftLe_5 h, matrixLeLift,
    addBound_484⟩

end Arithmetic.TangentFormHeights.PrimeCharPCondition
