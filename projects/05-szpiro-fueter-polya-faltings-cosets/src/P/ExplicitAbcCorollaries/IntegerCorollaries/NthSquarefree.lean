module
public import P.DiophantineApplications.AbcStatementSettings.QualitativeNaturalAbcPrimeCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

noncomputable def nthSquarefree (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def squarefreeGap (n : ℕ) : ℕ := nthSquarefree (n + 1) - nthSquarefree n

noncomputable def squarefreeGapMoment (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (squarefreeGap n : ℝ) ^ A) / N

def primeFactorsFactorization_2 (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def idealInProof_18 (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def wallSunSunIndex (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

end Arithmetic.IntegerAbcCorollaries
