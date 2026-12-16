module
public import P.NumberFieldHouses.CandidateOrderBounds.ResidualByPow

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

def PrimeCharPCondition_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) (ρ j)) ∈ submoduleInProof_76 p K r m k ρ

def PrimeSubmoduleCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (i : Fin d),
    (submoduleInProof_76 p K r m k (ρ i)).map (boxInProof_3 p K d r m i).toLinearMap ≤ submoduleInProof_128 p K d r m k ρ ∧
    (∀ f : MvPolynomial (IhCases r) K,
      boxInProof_3 p K d r m i (grpOver p (arithmeticInProof_2 r m) K f) = grpOver p (arithmeticInProof_34 d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : IhCases r → ℝ) (x : ℝ) (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)), Q ∈ submoduleDep p (arithmeticInProof_2 r m) K τ x →
      boxInProof_3 p K d r m i Q ∈ submoduleDep p (arithmeticInProof_34 d r m) K (fun y => τ y.1) x

def MvPolynomialIsHomogeneousCondition_16 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (IhCases.polynomialMvPolynomial_4, i) ^ δ i =
        mvPolynomialInProof_63 K d r h i * Q₁ + X (IhCases.polynomialMvPolynomial_4, i) ^ G * Q₂ + mvPolynomialInProof_157 K d r c i * Q₃

def MvPolynomialMvPolynomialCondition : Prop :=
  ∀ (K : Type) [Field K] (d r zMemO : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    mvPolynomialInProof_43 K d r zMemO E h δ d = ∏ i, X (IhCases.polynomialMvPolynomial_4, i) ^ univErase_6 d zMemO E δ i

end Arithmetic.BinaryForms.WittVectorWeights
