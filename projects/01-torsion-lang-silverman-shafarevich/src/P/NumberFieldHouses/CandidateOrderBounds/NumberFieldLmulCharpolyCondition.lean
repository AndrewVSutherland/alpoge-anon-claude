module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LocalResolutionData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard

def CardPrimeCondition : Prop :=
  ∀ q s l m κ d r k : ℕ, PrimeInfiniteCondition_2 q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → cardInProof d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : LocalResolutionData p (ResidueGeometry.PrimeFieldClosure p) d q, ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (∏ i, X (IhCases.polynomialMvPolynomial_4, i) ^ e i) ∈
        submoduleInProof_225 p (ResidueGeometry.PrimeFieldClosure p) d r m k (L.evalEqZero_4 r (submoduleMaxBeta_2 q m)) τ (inlInProof_4 d q r s l m κ τ)
          (submoduleMaxBeta_3 d q s l m κ) (d + 1)


def polynomialInProof_7 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def PrimeMvPolynomialCondition_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (ResidueGeometry.PrimeFieldClosure p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (rangeCoeff G 0 1) →
    ∀ (wittVectorSubfield_16 : WittVector p (ResidueGeometry.PrimeFieldClosure p)) (u w : Polynomial (WittVector p (ResidueGeometry.PrimeFieldClosure p))), IsUnit wittVectorSubfield_16 →
      u * polynomialInProof_7 G + w * Polynomial.derivative (polynomialInProof_7 G) = Polynomial.C wittVectorSubfield_16 →
      ∃ θ : Fin q → WittVector p (ResidueGeometry.PrimeFieldClosure p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (rangeCoeff G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure NumberFieldMvPolynomialRelInlData (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : IhCases r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (hNeBoundedDegree (𝓞 F) r K' G s₀ n₀ M i) = 0
  evalDistinct_2 : G.IsHomogeneous q
  coeff : ∀ i, varLocalHeight (G.coeff i) ≤ o
  metricStrictBound : ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = rangeCoeff G 0 1 * wittVectorSubfield_16 ∧
    u * polynomialInProof_7 G + w * Polynomial.derivative (polynomialInProof_7 G) = Polynomial.C wittVectorSubfield_16
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z IhCases.polynomialMvPolynomial_4 ≠ 0
  const : r * intLogHeight s₀ ≤ o ∧ intLogHeight n₀ ≤ o ∧ intLogHeight M ≤ o ∧ varLocalHeight Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : varLocalHeight (z IhCases.polynomialMvPolynomial_4) ≤ h + o ∧ varLocalHeight (z IhCases.valuationEqSubring) ≤ h + o
  norm_a : d * (h - o) ≤ intLogHeight (Algebra.norm ℤ (z IhCases.polynomialMvPolynomial_4))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : varLocalHeight (z IhCases.beta) ≤ (q * h - A + o) / r
  core : varLocalHeight (z IhCases.sMemEval) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ intLogHeight (Algebra.norm ℤ (z IhCases.lead))
  all : ∀ x, varLocalHeight (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

def NumberFieldLmulCharpolyCondition (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, varLocalHeight (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → rangeCoeff G a b ≠ 0 →
      cF d q r * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : IhCases r → 𝓞 F),
        AbcStatement.ht ((a : F) / b) ≤ h ∧
        NumberFieldMvPolynomialRelInlData d q r K' G' s₀ n₀ M Δ h (cF d q r * (logDiscr F + B)) A (heightOneSpectrumIntValuation q G a b) z

end Arithmetic.BinaryForms
