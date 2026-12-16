module
public import P.DiophantineApplications.AbcStatementSettings.Range
public import P.DiophantineApplications.AbcStatementSettings.ArithmeticCondition2

@[expose] public section

namespace Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl

def arithmeticExplicitInequalities_49 (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)

def arithmeticExplicitInequalities_53 (N k : ℕ) : ℕ := N * (k + 2).choose 2

def arithmeticExplicitInequalities_46 (N k : ℕ) : ℕ := 3 * (3 * k + 4) * arithmeticExplicitInequalities_53 N k

def arithmeticExplicitInequalities_44 (N k K : ℕ) : ℕ := 3 * arithmeticExplicitInequalities_53 N k * (arithmeticExplicitInequalities_49 k + K * (3 * k + 4))

def arithmeticExplicitInequalities_34 (N k e K C : ℕ) : ℕ :=
  3 * arithmeticExplicitInequalities_53 N k * (arithmeticExplicitInequalities_49 k * e + 2 * (arithmeticExplicitInequalities_44 N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e

noncomputable section

open NumberField Height IsDedekindDomain Real Module Arithmetic.SuperellipticCurves

def NumberFieldAevalIdentityCondition_5 : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), InjectiveAevalIdentityCondition ρ →
    aevalIdentity_39 ρ x ≠ 0 → aevalIdentity_39 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      normFinrank_2 (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀) ≤ arithmeticExplicitInequalities_49 k * (logHeightAevalIdentity ρ x + finrank ℚ L)

def HyperbolicNumberFieldCondition_2 : Prop :=
  ∀ N k e K C : ℕ, HyperbolicImpl N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, InjectiveAevalIdentityCondition ρ → ∀ (x₀ : L) (x : Fin (arithmeticExplicitInequalities_44 N k K + 1) → L), aevalIdentity_39 ρ x₀ ≠ 0 →
      (∀ i, aevalIdentity_39 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * aevalIdentity_39 ρ x₀ = aevalIdentity_39 ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + logHeightInProof_4 ρ + e)) →
      ∑ i, logHeightAevalIdentity ρ (x i) ≤ normFinrank_2 (heightOneSpectrum_7 ρ ∪ ⋃ i, heightOneSpectrum_9 ρ (x i)) +
          1 / ((arithmeticExplicitInequalities_46 N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + logHeightInProof_4 ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ arithmeticExplicitInequalities_34 N k e K C

def ArithmeticExplicitInequalities_20 : Prop := NumberFieldAevalIdentityCondition_5 → HyperbolicNumberFieldCondition_2

end

end Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl
