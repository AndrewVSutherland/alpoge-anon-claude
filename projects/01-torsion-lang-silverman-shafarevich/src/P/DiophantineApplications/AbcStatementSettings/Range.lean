module
public import P.DiophantineApplications.AbcStatementSettings.Hyperbolic

@[expose] public section

namespace Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl

open NumberField Height Real Module Polynomial Arithmetic.SuperellipticCurves

def HyperbolicConditionNumberField_3 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, HyperbolicCondition_2 N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (evalInProof_18 N f).encard ≤ B N s d

def HyperbolicCondition_4 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, HyperbolicImpl N (k + 2) → NumberFieldFinrankCondition_101 N k e (S N k e)

def PrimesSubCondition_2 (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, InjectiveAevalIdentityCondition ρ →
    ∀ (x₀ : L) (Y : Finset L), aevalIdentity_39 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, aevalIdentity_39 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * aevalIdentity_39 ρ x₀ = aevalIdentity_39 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + logHeightInProof_4 ρ + e)) →
      Y.card ≤ B

def HyperbolicCondition_3 (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, HyperbolicImpl N (k + 2) → PrimesSubCondition_2 N k e K (U N k e K)

def rangeFactorial_17 (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s

def rangeInProof_51 (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))

end Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl
