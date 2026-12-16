module
public import P.DiophantineApplications.AbcStatementSettings.Hyperbolic
public import P.DiophantineApplications.BoundedHeightCurvePoints.UniformCondition

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves

open NumberField Height IsDedekindDomain Real Module Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

def NumberFieldAevalIdentityCondition_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), InjectiveAevalIdentityCondition ρ → aevalIdentity_39 ρ x ≠ 0 →
    logHeight₁ x ≤ logHeightAevalIdentity ρ x + finrank ℚ L * log 2 ∧
      logHeightInProof_4 ρ ≤ 3 * (k + 1) * (logHeightAevalIdentity ρ x + finrank ℚ L * log 2)

def NumberFieldHeightOneSpectrum_71 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), InjectiveAevalIdentityCondition ρ → aevalIdentity_39 ρ x ≠ 0 → aevalIdentity_39 ρ x₀ ≠ 0 →
    z ^ N * aevalIdentity_39 ρ x₀ = aevalIdentity_39 ρ x → v ∉ heightOneSpectrum_7 ρ → v ∉ heightOneSpectrum_9 ρ x₀ → v ∈ heightOneSpectrum_9 ρ x →
    ∀ m : ℤ, (∀ a, m ≤ vAdd v (x - aevalIdentity_13 ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        vAdd v (aevalIdentityUniv ρ x) - ((k + 3).choose 2 : ℤ) * m

def NumberFieldHeightOneSpectrum_94 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), InjectiveAevalIdentityCondition ρ → aevalIdentity_39 ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ vAdd v (x - aevalIdentity_13 ρ a)⁻¹) →
      (w v : ℤ) ≤ vAdd v (aevalIdentityUniv ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * normFinrank v ≤
      ((k + 3).choose 2 : ℝ) * logHeightAevalIdentity ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def NumberFieldAevalIdentityCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), InjectiveAevalIdentityCondition ρ →
    aevalIdentity_39 ρ x ≠ 0 → aevalIdentity_39 ρ x₀ ≠ 0 → z ^ N * aevalIdentity_39 ρ x₀ = aevalIdentity_39 ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * normFinrank_2 (heightOneSpectrum_9 ρ x \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * logHeightAevalIdentity ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def ArithmeticCondition_412 : Prop := NumberFieldHeightOneSpectrum_71 → NumberFieldHeightOneSpectrum_94 → NumberFieldAevalIdentityCondition

def NumberFieldHeightOneSpectrum_121 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), normFinrank_2 {v : HeightOneSpectrum (𝓞 L) | vAdd v y ≠ 0} ≤
    2 * logHeight₁ y

def ArithmeticCondition_645 : Prop := NumberFieldHeightOneSpectrum_31 → NumberFieldHeightOneSpectrum_28 → NumberFieldHeightOneSpectrum_16 → NumberFieldHeightOneSpectrum_121

def NumberFieldAevalIdentityCondition_3 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), InjectiveAevalIdentityCondition ρ →
    aevalIdentity_39 ρ x ≠ 0 → aevalIdentity_39 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      normFinrank_2 (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀) ≤ c * (logHeightAevalIdentity ρ x + finrank ℚ L)

def ArithmeticCondition_647 : Prop := NumberFieldAevalIdentityCondition_2 → NumberFieldHeightOneSpectrum_121 → NumberFieldHeightOneSpectrum_16 → NumberFieldAevalIdentityCondition_3

end Arithmetic.SuperellipticCurves
