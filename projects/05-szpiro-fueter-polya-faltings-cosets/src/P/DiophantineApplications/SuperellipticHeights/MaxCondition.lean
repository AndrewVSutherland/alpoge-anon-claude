module
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic

@[expose] public section

namespace NatMulToCompTheory

open AbcStatement Corollaries Polynomial

def NumberFieldFinrankCondition_22 (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, RelativeInequalityAt d (1 / ((n : ℝ) + 1)) (A d n)

def LogMaxCondition_6 (c : ℝ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def MvPolynomialIsHomogeneousCondition_31 (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ rootSetNcard ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → rangeCoeff n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def NatDegreePrimeCondition (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ rootSetNcard ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      rangeCoeff n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def NatDegreeCoeffCondition_21 (k H c : ℕ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ k → (∀ i, |f.coeff i| ≤ (H : ℤ)) → 2 ≤ (f.rootSet ℂ).ncard →
    ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def MaxCondition_19 (C : ℕ → ℕ) : Prop := ∀ d, NumberFieldFinrankCondition_279 d (C d)

def MaxCondition_27 (C : ℕ → ℕ) : Prop := ∀ d, NumberFieldFinrankCondition_188 d (C d)

def MaxCondition_29 (C : ℕ → ℕ) : Prop := ∀ d, NumberFieldFinrankCondition_240 d (C d)

def MaxCondition_8 (C : ℕ → ℕ) : Prop := ∀ d, NumberFieldFinrankCondition_106 d (C d)

def MaxCondition_13 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 3 ≤ k → NumberFieldFinrankCondition_109 d k {2} (C d k)

def MaxCondition_16 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 2 ≤ k → NumberFieldFinrankCondition_109 d k {m | 3 ≤ m} (C d k)

def MaxCondition_17 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d n N : ℕ, ∀ ε : ℝ, 3 ≤ n → 1 / ((N : ℝ) + 1) ≤ ε → NumberFieldFinrankCondition_92 d n ε (C d n N)

def MaxCondition_25 (C : ℕ → ℕ) : Prop := ∀ d, NumberFieldFinrankCondition_226 d (C d)

def MaxCondition_3 (c : ℕ) : Prop := LogMaxCondition_6 c

def CastRingHomCoeffCondition (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → MvPolynomialIsHomogeneousCondition_31 n (C n)

def MaxCondition_12 (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → NatDegreePrimeCondition n (C n)

def MaxCondition_7 (C : ℕ → ℕ → ℕ) : Prop := ∀ k H, NatDegreeCoeffCondition_21 k H (C k H)

end NatMulToCompTheory
