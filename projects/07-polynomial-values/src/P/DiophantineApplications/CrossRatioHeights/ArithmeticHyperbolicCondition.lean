module
public import P.DiophantineApplications.AbcStatementSettings.ArithmeticCondition2
public import P.DiophantineApplications.AbcStatementSettings.IdealMvPolynomialCondition
public import P.DiophantineApplications.AbcStatementSettings.PairIsAlgebraicCondition
public import P.DiophantineApplications.CrossRatioHeights.NumberFieldFinrankCondition

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def CharZeroUltrafilterCondition : Prop :=
  ∀ (m : ℕ) (L : ℕ → Type) [∀ j, Field (L j)] [∀ j, CharZero (L j)] (ρ : ∀ j, Fin m → L j) (U : Ultrafilter ℕ),
    ∃ P₀ : Ideal (MvPolynomial (Fin m) ℚ), P₀.IsPrime ∧ (∀ G, G ∈ P₀ ↔ ∀ᶠ j in U, aeval (ρ j) G = 0) ∧
      ∀ᶠ j in U, ∀ G ∈ P₀, aeval (ρ j) G = 0

def CharZeroPiFinsetCondition : Prop :=
  ∀ (k n : ℕ) (P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ)) (q : MvPolynomial (Fin (k + n + 1)) ℚ), P₀.IsPrime →
    q ∉ Ideal.map (rename (elimInr_30 (n := n))) P₀ →
    ∃ (G₀ : MvPolynomial (Fin (k + 1)) ℚ) (D : ℕ), G₀ ∉ P₀ ∧
      ∀ (L : Type) [Field L] [CharZero L] (ρ : Fin (k + 1) → L), (∀ G ∈ P₀, aeval ρ G = 0) → aeval ρ G₀ ≠ 0 →
        ∀ Z : Finset L, D < Z.card → ∃ x : Fin n → L, (∀ i, x i ∈ Z) ∧ aeval (valuationLtOne_7 ρ x) q ≠ 0

def ConeNumberFieldCondition_3 : Prop :=
  ∀ (N k e : ℕ) (κ : ℝ), HyperbolicImpl N (k + 2) → ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, InjectiveAevalIdentityCondition ρ →
      ∀ (x₀ : L) (x : Fin (n + 1) → L), aevalIdentity_39 ρ x₀ ≠ 0 →
        (∀ i, aevalIdentity_39 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * aevalIdentity_39 ρ x₀ = aevalIdentity_39 ρ (x i)) ∧
          logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
          log |(discr L : ℝ)| ≤ κ * (logHeight₁ (x i) + logHeightInProof_4 ρ + e)) →
        ∑ i, logHeightAevalIdentity ρ (x i) ≤ normFinrank_2 (heightOneSpectrum_7 ρ ∪ ⋃ i, heightOneSpectrum_9 ρ (x i)) +
          ε * logHeight (valuationLtOne_7 ρ x) + log |(discr L : ℝ)| + e * C →
        logHeight₁ (x 0) ≤ C'

def LiftCondition_11 : Prop :=
  NumberFieldAevalIdentityCondition_2 → NumberFieldAevalIdentityCondition → NumberFieldAevalIdentityCondition_3 → Arithmetic.V.BoundedDegreeImpl.NumberFieldLogHeightCondition_8 →
    Arithmetic.IsDedekindDomainHeightOneSpectrumTheory.NumberFieldHeightOneSpectrum_16 → ConeNumberFieldCondition_3

def ArithmeticHyperbolicCondition_55 : Prop :=
  IdealMvPolynomialCondition_82 → CharZeroUltrafilterCondition → CharZeroPiFinsetCondition → ConeNumberFieldCondition_3 → Arithmetic.PreperiodicPoints.NumberFieldFinrankCondition_21 →
    ∀ (N k e : ℕ) (κ : ℝ), HyperbolicImpl N (k + 2) → NumberFieldFinrankCondition_17 N k e κ

end Arithmetic.SuperellipticCurves
