module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.CorollariesCondition3

@[expose] public section

namespace Corollaries

open PowerSeries

noncomputable def derivativeInProof_7 {R : Type} [CommRing R] (j₀ : R) (φ : R⟦X⟧) : R⟦X⟧ :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2 * ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)) +
    derivative φ ^ 4 * ((C j₀ + φ) ^ 2 - 1968 * (C j₀ + φ) + 2654208) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2) -
    derivative φ ^ 2 * ((C j₀ + X) ^ 2 - 1968 * (C j₀ + X) + 2654208) *
      ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)

def corollariesInProof_143 (j₀ : ℤ) (N : ℕ) : ℤ :=
  2 * 1728 ^ 2 * ((N : ℤ) - 1) *
    (1728 ^ 2 * (N : ℤ) * ((N : ℤ) - 2) + if j₀ = 0 then 2654208 else 2239488)

def ConstantCoeffCoeffCondition : Prop :=
  ∀ (R : Type) [CommRing R] (j₀ : ℤ) (φ : R⟦X⟧) (N : ℕ), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N →
    constantCoeff φ = 0 →
      coeff (N + 1) (derivativeInProof_7 (j₀ : R) φ) =
        (corollariesInProof_143 j₀ N : R) * coeff 1 φ ^ 3 * coeff N φ +
          coeff (N + 1) (derivativeInProof_7 (j₀ : R) (trunc N φ : R⟦X⟧))

def supportCoeff_12 (Q : Polynomial ℤ) : ℕ := ∑ i ∈ Q.support, (Q.coeff i).natAbs

def PolynomialCastRingHomCondition (H : ℕ) (e : ℤ) (P : Polynomial ℚ) : Prop :=
  ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧
    (supportCoeff_12 Q : ℚ) ≤ (H : ℚ) ^ (2 * e)

def PolynomialNatAbsCondition : Prop :=
  ∀ H : ℕ, 2 ≤ H →
    (∀ (e e' : ℤ) (P : Polynomial ℚ), e ≤ e' → PolynomialCastRingHomCondition H e P → PolynomialCastRingHomCondition H e' P) ∧
    (∀ e : ℤ, PolynomialCastRingHomCondition H e 0) ∧
    PolynomialCastRingHomCondition H 0 Polynomial.X ∧
    (∀ c : ℤ, c.natAbs ≤ H → PolynomialCastRingHomCondition H 1 (Polynomial.C (c : ℚ))) ∧
    (∀ (e f : ℤ) (P Q : Polynomial ℚ), PolynomialCastRingHomCondition H e P → PolynomialCastRingHomCondition H f Q →
      PolynomialCastRingHomCondition H (e + f) (P * Q)) ∧
    (∀ (e : ℤ) (P Q : Polynomial ℚ), PolynomialCastRingHomCondition H e P → PolynomialCastRingHomCondition H e Q →
      PolynomialCastRingHomCondition H (e + 1) (P + Q)) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), PolynomialCastRingHomCondition H e P → PolynomialCastRingHomCondition H e (-P)) ∧
    (∀ (e : ℤ) (c : ℤ) (P : Polynomial ℚ), c.natAbs ≤ H → PolynomialCastRingHomCondition H e P →
      PolynomialCastRingHomCondition H (e + 1) (Polynomial.C (c : ℚ) * P)) ∧
    (∀ (e : ℤ) (m : ℕ) (L : ℤ) (P : Polynomial ℚ), L ≠ 0 → L ∣ (H : ℤ) ^ m →
      PolynomialCastRingHomCondition H e (Polynomial.C (L : ℚ) * P) → PolynomialCastRingHomCondition H (e + m) P) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), PolynomialCastRingHomCondition H e (Polynomial.X ^ 3 * P) → PolynomialCastRingHomCondition H e P) ∧
    (∀ (A B : (Polynomial ℚ)⟦X⟧) (w w' v : ℕ → ℤ) (M : ℕ), M + 1 ≤ H →
      (∀ i ≤ M, PolynomialCastRingHomCondition H (w i) (coeff i A)) → (∀ j ≤ M, PolynomialCastRingHomCondition H (w' j) (coeff j B)) →
      (∀ i j, i + j ≤ M → w i + w' j ≤ v (i + j)) →
        ∀ k ≤ M, PolynomialCastRingHomCondition H (v k + 1) (coeff k (A * B))) ∧
    (∀ (e E : ℕ) (P : Polynomial ℚ), PolynomialCastRingHomCondition H e P → e ≤ E →
      ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ E) • P ∧
        ∀ i, (Q.coeff i).natAbs ≤ H ^ (E + e))

def PolynomialConstantCoeffCondition : Prop :=
  ∀ (H N : ℕ) (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N → 30240 ≤ H →
    N + 2 ≤ H → constantCoeff φ = 0 → coeff 1 φ = Polynomial.X →
    (∀ k, 2 ≤ k → k < N → PolynomialCastRingHomCondition H (100 * ((k : ℤ) - 1) - 50) (coeff k φ)) →
      PolynomialCastRingHomCondition H (100 * ((N : ℤ) - 1) - 60)
        (coeff (N + 1) (derivativeInProof_7 (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)))

def CorollariesCondition_407 : Prop := PolynomialNatAbsCondition → PolynomialConstantCoeffCondition

def CorollariesCondition_379 : Prop :=
  ConstantCoeffCoeffCondition → PolynomialNatAbsCondition → PolynomialConstantCoeffCondition → PolynomialNatDegreeCondition_12

end Corollaries
