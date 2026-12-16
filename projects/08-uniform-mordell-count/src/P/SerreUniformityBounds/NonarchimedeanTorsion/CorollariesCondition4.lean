module
public import P.SerreUniformityBounds.JInvariantValuations.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module PowerSeries Matrix

noncomputable def mvPolynomialInProof_214 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ k, MvPolynomial.C (b k) * MvPolynomial.X 0 ^ (k.1 : ℕ) * MvPolynomial.X 1 ^ (k.2 : ℕ)

def CharZeroMvPolynomialCondition_41 (p M : ℕ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧), CorollariesCondition_14 p j₀ u →
    PowerSeriesCoeffCondition (j₀ : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] B

def CoeffCondition_13 (H : ℝ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ m, ∃ z : ℤ, B.coeff m = z ∧ |(z : ℝ)| ≤ H

def NumberFieldHeightOneSpectrum_45 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : L) (S : Finset (HeightOneSpectrum (𝓞 L))), x ≠ 0 →
    ∑ w ∈ S, (max (vAdd w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤ Height.logHeight₁ x

def CharZeroPrimeCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ : ℤ) (u u' : K), p.Prime →
    CorollariesCondition_14 p j₀ u → CorollariesCondition_14 p j₀ u' → u' = u ∨ u' * u = 1

def PrimeMatrixCondition_20 : Prop :=
  PolynomialNatDegreeCondition_3 → CharZeroPrimeCondition_4 → ∀ p D M : ℕ, p.Prime → corollariesInProof_4 ≤ p → D ≤ 10 ^ 9 →
    M ≤ 10 ^ 16 → ∃ A : Matrix (Fin (4 * M)) (Fin (D + 1) × Fin (D + 1)) ℤ,
      (∀ i k, |(A i k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧ ∀ b : Fin (D + 1) × Fin (D + 1) → ℚ,
        (A.map (Int.cast : ℤ → ℚ)) *ᵥ b = 0 ↔ CharZeroMvPolynomialCondition_41 p M (mvPolynomialInProof_214 D b)

def PrimeMvPolynomialCondition_51 : Prop :=
  PolynomialNatDegreeCondition_3 → CharZeroPrimeCondition_4 → PrimeMatrixCondition_20 → ∀ p : ℕ, p.Prime → corollariesInProof_4 ≤ p →
    ∃ B : MvPolynomial (Fin 2) ℚ, B ≠ 0 ∧ (∀ i, B.degreeOf i < 10 ^ 5) ∧
      CoeffCondition_13 ((p : ℝ) ^ 10 ^ 11) B ∧ CharZeroMvPolynomialCondition_41 p (10 ^ 9) B

def NumberFieldHeightOneSpectrum_63 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (B : MvPolynomial (Fin 2) ℚ) (H : ℝ) (M : ℕ) (j₀ : ℤ) (φ : L⟦X⟧) (x y : L),
    CoeffCondition_13 H B →
    (X : L⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : L) + X, C (j₀ : L) + φ] B →
    (∀ μ, w.valuation L (coeff μ φ) ≤ 1) → w.valuation L (x - j₀) < 1 →
    (∀ μ, w.valuation L (y - j₀ - (trunc μ φ).eval (x - j₀)) ≤ w.valuation L (x - j₀) ^ μ) →
      w.valuation L (MvPolynomial.aeval ![x, y] B) ≤ w.valuation L (x - j₀) ^ M

def MatrixCastCondition_5 : Prop :=
  ∀ (R : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix (Fin R) ι ℤ) (H : ℝ), 1 ≤ H →
    (∀ i k, |(A i k : ℝ)| ≤ H) → ∃ s : Finset (ι → ℤ),
      (∀ v ∈ s, A *ᵥ v = 0 ∧ ∀ k, |(v k : ℝ)| ≤ ((R + 1) * H) ^ R) ∧
      ∀ b : ι → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ b = 0 →
        b ∈ Submodule.span ℚ ((fun v : ι → ℤ => fun k => (v k : ℚ)) '' (s : Set (ι → ℤ)))

def MvPolynomialPrimeCondition_14 : Prop :=
  PolynomialNatDegreeCondition_3 → MvPolynomialPrimeCondition_3 → CharZeroMvPolynomialCondition_37 → CharZeroPrimeCondition_4 → PrimeMatrixCondition_20 →
    ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → corollariesInProof_4 ≤ p → B ≠ 0 →
      (∀ i, B.degreeOf i < 10 ^ 5) → ∃ b,
        CharZeroMvPolynomialCondition_41 p (3 * 10 ^ 15) (mvPolynomialInProof_214 (2 * 10 ^ 8) b) ∧
          IsRelPrime (mvPolynomialInProof_214 (2 * 10 ^ 8) b) B

def MvPolynomialPrimeCondition_15 : Prop :=
  PolynomialNatDegreeCondition_3 → MvPolynomialPrimeCondition_3 → CharZeroMvPolynomialCondition_37 → CharZeroPrimeCondition_4 → PrimeMatrixCondition_20 → MatrixCastCondition_5 →
    MvPolynomialPrimeCondition_14 → ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → corollariesInProof_4 ≤ p →
      B ≠ 0 → (∀ i, B.degreeOf i < 10 ^ 5) → ∃ A : MvPolynomial (Fin 2) ℚ,
        (∀ i, A.degreeOf i ≤ 2 * 10 ^ 8) ∧ CoeffCondition_13 ((p : ℝ) ^ 10 ^ 33) A ∧
          CharZeroMvPolynomialCondition_41 p (3 * 10 ^ 15) A ∧ IsRelPrime A B

def NumberFieldPolynomialCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (f : Polynomial ℤ) (x : L), f ≠ 0 →
    Polynomial.aeval x f = 0 → ht x ≤ log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)

def MvPolynomialIsRelPrimeCondition : Prop :=
  ∀ (A B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ), 1 ≤ H → IsRelPrime A B →
    (∀ i, A.degreeOf i ≤ D) → (∀ i, B.degreeOf i ≤ D) → CoeffCondition_13 H A →
    CoeffCondition_13 H B → ∃ f : Polynomial ℤ, f ≠ 0 ∧
      (∑ i ∈ f.support, |(f.coeff i : ℝ)|) ≤ (4 * (D + 1) ^ 2 * H) ^ (2 * D) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x y : K), MvPolynomial.aeval ![x, y] A = 0 →
        MvPolynomial.aeval ![x, y] B = 0 → Polynomial.aeval x f = 0

def NumberFieldMvPolynomialCondition_42 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ) (x y : L),
    1 ≤ H → (∀ i, B.degreeOf i ≤ D) → CoeffCondition_13 H B →
      ht (MvPolynomial.aeval ![x, y] B) ≤ Real.log H + 2 * Real.log (D + 1) + D * (ht x + ht y)

def CorollariesCondition_442 : Prop :=
  NumberFieldWeierstrassCurveCondition_36 → PolynomialNatDegreeCondition_3 → MvPolynomialPrimeCondition_3 → CharZeroMvPolynomialCondition_37 → NumberFieldWeierstrassCurveCondition_34 →
    NumberFieldHeightOneSpectrum_45 → CharZeroPrimeCondition_4 → PrimeMatrixCondition_20 → PrimeMvPolynomialCondition_51 → NumberFieldHeightOneSpectrum_63 →
    MatrixCastCondition_5 → MvPolynomialPrimeCondition_14 → MvPolynomialPrimeCondition_15 → NumberFieldPolynomialCondition → MvPolynomialIsRelPrimeCondition → NumberFieldMvPolynomialCondition_42 →
      NumberFieldWeierstrassCurveCondition_38

end Corollaries
