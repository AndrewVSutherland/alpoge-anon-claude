module
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition2
public import P.EffectiveHeightBounds.LinearRecurrences.CardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def arithmeticRoth_38 {n : ℕ} (e z : Fin n → ℂ) (m : ℕ) : ℂ := ∑ s, e s * z s ^ m

def univFilter_7 {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s => ‖z s‖ = R), e s * z s ^ m

def ArithmeticRothCondition_2 {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ j, ‖x j‖ = 1

def arithmeticRoth_11 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) : ℂ := ∏ j, x j ^ b j

def arithmeticRoth_16 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (x : Fin s → ℂ) : ℂ :=
  ∑ i, c i * arithmeticRoth_11 x (e i)

def arithmeticRoth_43 {s : ℕ} (D : ℕ) (x : Fin s → ℂ) : ℝ :=
  ∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re

def arithmeticRoth_25 (d h : ℕ) : ℕ := 2 * 3 ^ (d * (4 * h + 1))

def arithmeticRoth_29 (d : ℕ) : ℕ := 4 * d ^ 2 * (2 ^ (d + 2) + 1) ^ (d + 1)

def arithmeticRoth_19 (n d h : ℕ) : ℕ := (n * h * arithmeticRoth_29 d + 2 * n + 2) ^ n + 1

def factorialInProof_28 (n β : ℕ) : ℕ := n.factorial * (β + 1) ^ n

def arithmeticRoth_28 (n k : ℕ) : ℕ := 16 * (n + 1) ^ 2 * k ^ 4

def arithmeticRoth_35 (n k κ : ℕ) : ℕ := 4 * κ * (2 * arithmeticRoth_28 n k + 1) ^ n + 1

def arithmeticRoth_8 (s D₀ : ℕ) : ℕ := 2 * s * D₀ + 1

def finsuppEquivFunOnFinite {s : ℕ} (D : ℕ) (b : Fin s → Fin (2 * D)) : Fin s → ℤ := fun j => (b j : ℤ) - D

def arithmeticRoth_14 (s D₀ : ℕ) : ℕ := (s * (2 * s * D₀ + 2 * D₀ + 1) + 1) * (s + 1)

def arithmeticRoth_17 (s m D₀ h : ℕ) : ℕ :=
  m * ((m + 1) ^ arithmeticRoth_14 s D₀ * (arithmeticRoth_14 s D₀ * (h + D₀ + 1) + 1) + h + 1)

def polynomialInProof_14 {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) : Polynomial (Polynomial R) :=
  Matrix.det (Matrix.of fun a b =>
    (if a = b then Polynomial.C Polynomial.X else 0) - (A a b).map Polynomial.C)

def factorialInProof_32 (N T hA : ℕ) : ℕ := N.factorial * (T + 2) ^ N * (N * hA + 1)

def factorialInProof_36 (d s m D₀ h : ℕ) : ℕ :=
  ((2 * arithmeticRoth_8 s D₀) ^ s + 1) *
    3 ^ (2 * d * factorialInProof_32 ((2 * arithmeticRoth_8 s D₀) ^ s) (arithmeticRoth_14 s D₀) (arithmeticRoth_17 s m D₀ h))

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def rangeSup_2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d h D : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun n' => A n' 0 d (2 * arithmeticRoth_25 d h * n * h)) *
      (1 + 2 * n * h + D) + 2 * arithmeticRoth_25 d h * (n + 2 * d * h) + 1

def torsionBoundFactorial (n d h : ℕ) : ℕ :=
  let Lt := torsionBound d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := factorialInProof_36 d n (2 * n) (factorialInProof_28 n (arithmeticRoth_19 n d hν)) hc
  let k := 2 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (arithmeticRoth_35 n k (3 ^ (d * (n * arithmeticRoth_28 n k * hν + 1))) + 2)

def arithmeticRoth_44 (k H : ℕ) : ℕ := 8 * k ^ 3 * (H + 1)

def torsionBoundInProof (k H d : ℕ) : ℕ := k * (arithmeticRoth_44 k H + torsionBound d * H + 1)

def rangeFactorial_5 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => torsionBound d *
    ((Finset.range (k + 1)).sup (fun n => rangeSup_2 A n d (torsionBoundInProof k H d) (C k d * (1 + k * H))) + 1)

def rangeFactorial_3 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => torsionBound d *
    ((Finset.range (k + 1)).sup (fun n => rangeSup_2 A n d (torsionBoundInProof k H d) (C k d * (1 + k * H)) +
      torsionBoundFactorial n d (torsionBoundInProof k H d)) + 1)

end Arithmetic.Roth.Subspace
