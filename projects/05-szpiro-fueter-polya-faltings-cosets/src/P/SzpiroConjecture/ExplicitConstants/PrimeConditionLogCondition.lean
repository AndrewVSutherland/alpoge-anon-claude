module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PowStrictBound

@[expose] public section

namespace Corollaries.DivisorsPowLogLeSelfTheory
open AbcStatement

def corollariesInProof_94 (d M : ℕ) : ℕ := 2 * ((d + 1) * M) ^ (d + 1)

def logInProof_57 (K d M : ℕ) : ℕ :=
  corollariesInProof_94 d M + 3 * 256 ^ d + Nat.log 2 ((K ^ 2 * corollariesInProof_94 d M ^ 9) ^ d)

def logInProof_55 (K j : ℕ) : ℕ :=
  13 + 6 * Nat.log 2 K + (8 * (6 * (j + 1)) ^ (2 ^ (6 * (j + 1)) + 1)) ^ (6 * (j + 1))

def PolynomialNatDegreeCondition_18 (d : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), P.natDegree = d → (∀ i, |P.coeff i| ≤ (M : ℤ)) →
    ∀ (x : ℤ) (n : ℕ), P.eval x = (n.factorial : ℤ) → n ≤ B M ∧ |x| ≤ (M : ℤ) + n.factorial

def LogRangeCondition_2 (c : ℕ) : Prop :=
  ∀ a X : ℕ, 2 ≤ a → Nat.log a X ≤ 5 * (((Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card + c)

def PrimeFibCondition_6 (c : ℕ) : Prop :=
  ∀ y n : ℕ, c + 10 * y ≤ n → ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n

def PrimeCondition_31 (N : ℕ → ℕ) : Prop :=
  ∀ a j n : ℕ, 2 ≤ a → N j ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - 1 / ((j : ℝ) + 1)) ≤ p

def LogPrimeConditionCondition (K : ℕ → ℕ) : Prop :=
  (∀ e : ℕ, PolynomialNatDegreeCondition_18 (e + 2) (logInProof_57 (K (2 * e + 3)) (e + 2))) ∧
    LogRangeCondition_2 (84 + 24 * Nat.log 2 (K 23)) ∧
    PrimeFibCondition_6 (80 + 8 * Nat.log 2 (K 5)) ∧
    PrimeCondition_31 (logInProof_55 (K 1))

def FactorialLogCondition_2 : Prop :=
  ∀ n B T : ℕ, 1 ≤ T → n.factorial ≤ B * T ^ n → n ≤ 3 * T + Nat.log 2 B

def PolynomialNatDegreeCondition_22 : Prop :=
  ∀ (P : Polynomial ℤ) (e M : ℕ), P.natDegree = e + 2 → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ, x ≠ 0 →
    |((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * P.eval x -
        (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1)) ^ (e + 2)| ≤
      (corollariesInProof_94 (e + 2) M : ℤ) * |x| ^ e

def PolynomialNatDegreeCondition_20 : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), 1 ≤ P.natDegree → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ,
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree ∧ |x| ≤ M + |P.eval x|

def FactorialConditionLogCondition : Prop :=
  FactorialLogCondition_2 → PolynomialNatDegreeCondition_22 → PolynomialNatDegreeCondition_20 → ∀ e K : ℕ,
    FactorialCondition_5 (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K →
      PolynomialNatDegreeCondition_18 (e + 2) (logInProof_57 K (e + 2))

def LogCondition_37 : Prop :=
  ∀ K : ℕ, CorollariesCondition_45 (1 / (((23 : ℕ) : ℝ) + 1)) K → LogRangeCondition_2 (84 + 24 * Nat.log 2 K)

def LogCondition_19 : Prop :=
  ∀ K : ℕ, FibNaturalRadicalCondition (1 / (((5 : ℕ) : ℝ) + 1)) K → PrimeFibCondition_6 (80 + 8 * Nat.log 2 K)

def DivisorsCardCondition_5 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n.divisors.card ^ k ≤ k ^ (k * 2 ^ k) * n

def PrimeConditionLogCondition_2 : Prop :=
  DivisorsCardCondition_5 → ∀ K : ℕ, CorollariesCondition_47 (1 / (((1 : ℕ) : ℝ) + 1)) K →
    PrimeCondition_31 (logInProof_55 K)

theorem eqZeroOrPosOnePos_2 (hG : FactorialLogCondition_2) (hD : PolynomialNatDegreeCondition_22) (hV : PolynomialNatDegreeCondition_20)
    (hF : FactorialConditionLogCondition) (hW : LogCondition_37) (hCompInProof_9 : LogCondition_19)
    (hτ : DivisorsCardCondition_5) (hL : PrimeConditionLogCondition_2) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : LogPrimeConditionCondition K := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcf (n : ℕ) : MaxGcdCondition (1 / ((n : ℝ) + 1)) (K n) :=
    gcdGcdPosOfNeZeroLeft_2 naturalRadicalPrimeFactorsPow _ _ (hpos n) (hK n)
  have honeImpl (n : ℕ) : (1 : ℝ) ≤ K n := by
    rcases Nat.eq_zero_or_pos (K n) with h | h
    · have := hK n 1 1 2 one_pos one_pos (by simp) rfl
      rw [h] at this
      norm_num at this
    · exact_mod_cast h
  exact ⟨fun e => hF hG hD hV e _
      (hprimKey naturalRadicalPrimeFactorsPow naturalRadicalPrimeFactors _ _ (hpos _) (hcf _)),
    hW _ (hfullLeSelfPow naturalRadicalPrimeFactorsPow hfullNaturalRadical _ _ (hpos _) (honeImpl _) (hK _)),
    hCompInProof_9 _ (fibFibPos naturalRadicalPrimeFactorsPow fibCondition _ _ (hpos _) (hcf _)),
    hL hτ _ (gcdPowNeZero naturalRadicalPrimeFactorsPow _ _ (hpos _) (hcf _))⟩

end Corollaries.DivisorsPowLogLeSelfTheory
