module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

namespace Corollaries.ConductorCountBounds

open AbcStatement MeasureTheory

def negCubicDiscr (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

def PrimeCondition (A B : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def natAbsPrimeFactors_2 (A B : ℤ) : ℕ :=
  ∏ p ∈ (negCubicDiscr A B).natAbs.primeFactors with 5 ≤ p, if (p : ℤ) ∣ A then p ^ 2 else p

def integralExistsLift (A B : ℤ) : ℕ := max (A.natAbs ^ 3) (B.natAbs ^ 2)

def gcdNatAbs (A B : ℤ) : ℕ := Nat.gcd (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)

def corollariesInProof_55 (A B : ℤ) : ℤ := 4 * A ^ 3 / (gcdNatAbs A B : ℤ)

def corollariesInProof_58 (A B : ℤ) : ℤ := 27 * B ^ 2 / (gcdNatAbs A B : ℤ)

def corollariesInProof_70 (A B : ℤ) : ℤ := corollariesInProof_55 A B + corollariesInProof_58 A B

def natAbsInProof_7 (A B : ℤ) : ℕ × ℕ :=
  if 0 < corollariesInProof_55 A B then ((corollariesInProof_55 A B).natAbs, (corollariesInProof_58 A B).natAbs)
  else if 0 < corollariesInProof_70 A B then ((corollariesInProof_70 A B).natAbs, (corollariesInProof_55 A B).natAbs)
  else ((corollariesInProof_58 A B).natAbs, (corollariesInProof_70 A B).natAbs)

def gcdNatAbs_2 (A B : ℤ) : ℕ :=
  ∏ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors with
    (5 : ℕ) ≤ p ∧ ¬ ((p : ℕ) : ℤ) ∣ corollariesInProof_55 A B * corollariesInProof_58 A B * corollariesInProof_70 A B, p

def corollariesInProof_92 (A B : ℤ) : ℚ := ((6912 * A ^ 3 : ℤ) : ℚ) / (negCubicDiscr A B : ℚ)

def maxNumInProof_2 (A B : ℤ) : ℕ := max (corollariesInProof_92 A B).num.natAbs (corollariesInProof_92 A B).den

def PrimeConditionCondition (X Z : ℝ) (A B : ℤ) : Prop :=
  PrimeCondition A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ negCubicDiscr A B ≠ 0 ∧
    (natAbsPrimeFactors_2 A B : ℝ) ≤ X ∧ Z ≤ (integralExistsLift A B : ℝ)

def corollariesInProof_28 (σ : ℤ) (X : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ∧ (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ≤ X}

def corollariesInProof_72 (σ : ℤ) (X Z : ℝ) : Set (ℝ × ℝ) := {p | p ∈ corollariesInProof_28 σ X ∧ |p.1| ^ 3 ≤ Z}

noncomputable def volumeToReal (σ : ℤ) : ℝ := (volume (corollariesInProof_28 σ 1)).toReal

noncomputable def volumeToReal_2 (σ : ℤ) (X a : ℝ) : ℝ :=
  (volume {b : ℝ | (a, b) ∈ corollariesInProof_28 σ X}).toReal

noncomputable def corollariesInProof_44 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 10

def corollariesInProof_20 (σ : ℤ) (X Z : ℝ) : Set (ℤ × ℤ) :=
  {q | 0 < σ * negCubicDiscr q.1 q.2 ∧ ((σ * negCubicDiscr q.1 q.2 : ℤ) : ℝ) ≤ X ∧
    ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z}

def NumberFieldFinrankCondition_22 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)

def CoprimeNaturalRadicalCondition (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (naturalRadical (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C n * Y * X ^ (1 / ((n : ℝ) + 1))

def MvPolynomialCardCondition_19 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (naturalRadical (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C * Y * X ^ η

def corollariesInProof_10 : ℕ := 2 ^ 12 * 3 ^ 14

def arithmeticExplicitInequalities_3 (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 1)

def maxInProof_48 (K : ℕ → ℕ) : ℕ := max 2 (K 34 ^ 7 * (31 * corollariesInProof_10) ^ 8)

def maxInProof_39 (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  36 * corollariesInProof_10 * arithmeticExplicitInequalities_3 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79)) *
    maxInProof_48 K

def maxInProof_21 (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  maxInProof_39 K C n * (1 + corollariesInProof_10 * maxInProof_48 K + 36 * (n + 1))

def corollariesInProof_21 (n : ℕ) : ℕ := 104 * arithmeticExplicitInequalities_3 (3 * n + 2) ^ 3

def allDegreesFormRange (C : ℕ → ℕ) (n : ℕ) : ℕ := corollariesInProof_21 n + 9 + C n

def corollariesInProof_78 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 5 * (C₁ n + C₂ n)

def corollariesInProof_56 (C : ℕ → ℕ) (n : ℕ) : ℕ := 1044 + C n

end Corollaries.ConductorCountBounds
