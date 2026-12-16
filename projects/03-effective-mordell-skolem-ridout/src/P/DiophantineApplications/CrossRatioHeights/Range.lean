module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticCondition3
public import P.DiophantineApplications.CrossRatioHeights.MvPolynomialNumberFieldCondition

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height

def MvPolynomialIsWeightedHomogeneous_9 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def MvPolynomialIsWeightedHomogeneous_10 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def arithmeticExplicitInequalities_36 (m : ℕ) : ℕ := 151200 * m + 302399

def rangeInProof_81 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (arithmeticExplicitInequalities_36 m)

def rangeInProof_26 (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (arithmeticExplicitInequalities_36 m) + d ^ 3 + d ^ 2)))

def rangeInProof_73 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := rangeInProof_81 (fun d n => 4 * E 5 d n) m

def rangeInProof_62 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := rangeInProof_26 (C 5) m

def rangeInProof_74 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := rangeInProof_73 E (2 * m + 1)

def rangeInProof_67 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * rangeInProof_62 C (2 * m + 1) ^ 2

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl
