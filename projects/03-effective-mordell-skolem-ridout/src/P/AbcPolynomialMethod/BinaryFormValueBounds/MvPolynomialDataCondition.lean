module
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
public import P.AbcPolynomialMethod.BinaryFormValueBounds.CoefficientNorm

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

abbrev notAlgebraicIndependent : Fin 2 → ℕ := fun _ => 2

def arithmeticRoth_51 (a b : ℕ) : Fin 2 → ℝ := ![(a : ℝ), (b : ℝ)]

def wittVectorSubfield_4 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) notAlgebraicIndependent) :=
  aeval (aevalIdentity p notAlgebraicIndependent (ResidueGeometry.PrimeFieldClosure p)) Φ

def MvPolynomialDataCondition_14 : Prop :=
  ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), DataImpl a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ intLogHeight D ≤ 8 * δ * (Real.log (max 1 (IsOpenIsConnectedCondition Φ)) + δ) ∧
  ∀ ν : ℕ, 1 ≤ ν → ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → (δ + ν + 2) ^ 5 < p →
  ∀ x : Fin 2 → ℤ, ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) notAlgebraicIndependent) (e : ℝ),
    e ≤ Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1 ∧
    Q ∈ submoduleDep p notAlgebraicIndependent (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_51 a b) e ∧
    ev (ResidueGeometry.PrimeFieldClosure p) notAlgebraicIndependent (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) x) Q ≠ 0 ∧
    ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) notAlgebraicIndependent), K ≤ (δ + ν + 2) ^ 3 ∧
      (∀ j, A j ∈ submoduleDep p notAlgebraicIndependent (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_51 a b) (e + arithmeticRoth_51 a b i * K - δ * ν)) ∧
      grpOver p notAlgebraicIndependent (ResidueGeometry.PrimeFieldClosure p) (X i) ^ K * Q = ∑ j ∈ Finset.range (ν + 1),
        (wittVectorSubfield_4 p Φ).coeff 0 ^ (p * (ν - j)) * (wittVectorSubfield_4 p Φ).coeff 1 ^ j * A j

end Arithmetic.Roth
