module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ArtinLSeries.Filter

def A : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

def coeffGt (v : Fin 3) : ℝ := 1 - A v

def gam : ℝ := (∑ v, coeffGt v * Real.log (coeffGt v) - ∑ v, A v * Real.log (A v)) / 2

def ev (x : ℝ) (v : Fin 3) : ℤ := 1 + ∑ v' ∈ Finset.univ.erase v, ⌊A v' / x⌋

def matrixInProof_16 (x : ℝ) : ℝ := max 0 (x - ∑ v, |coeffGt v - (ev x v : ℝ) * x|) / 2

def subringInProof_13 (r : ℕ) : ℕ := (r + 2).choose 3

def mulEqZero : Fin 3 → Option ℤ := ![some (-1), some (-2), none]

def artinLSeriesFilter_5 : ℝ := 14 / 25

def matrixInProof_123 : ℝ := 6 / 25

def artinLSeriesFilter_4 : ℝ := 4 / 25

def FInProof (σ τ : ℝ) : ℝ := artinLSeriesFilter_5 + matrixInProof_123 * (σ + τ) + artinLSeriesFilter_4 * σ * τ

def det : ℝ := artinLSeriesFilter_5 * artinLSeriesFilter_4 - matrixInProof_123 ^ 2

def la (v : Fin 3) : ℝ := Real.sqrt (coeffGt v * A v)

def succPos (v : Fin 3) : ℝ[X] :=
  match mulEqZero v with
  | some t => Polynomial.C ((artinLSeriesFilter_5 + matrixInProof_123 * t) / la v) + Polynomial.C ((matrixInProof_123 + artinLSeriesFilter_4 * t) / la v) * X
  | none => Polynomial.C (matrixInProof_123 / la v) + Polynomial.C (artinLSeriesFilter_4 / la v) * X

def primrecGtUnpair_3 (v : Fin 3) : ℝ[X] :=
  match mulEqZero v with
  | some t => Polynomial.C (Real.sqrt det / la v) * (X - Polynomial.C (t : ℝ))
  | none => Polynomial.C (Real.sqrt det / la v)

def polynomialInProof_45 : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C artinLSeriesFilter_5 + Polynomial.C matrixInProof_123 * (X : ℝ[X])) +
    Polynomial.C (Polynomial.C matrixInProof_123 + Polynomial.C artinLSeriesFilter_4 * (X : ℝ[X])) * (X : Polynomial (Polynomial ℝ))

def matrixInProof_322 (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j => ((polynomialInProof_45 ^ r).coeff j).coeff i

def matrixInProof_19 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k l => (Polynomial.C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * succPos v ^ (r - (l : ℕ)) *
    primrecGtUnpair_3 v ^ (l : ℕ)).coeff k

def sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : ℝ :=
  Real.sqrt ((r.choose l : ℕ) : ℝ) * la v ^ (r - (l : ℕ)) * (Real.sqrt det / la v) ^ (l : ℕ)

def matrixInProof_56 (r : ℕ) (y : Fin (r + 1) → ℝ) : ℝ := y ⬝ᵥ ((matrixInProof_322 r)⁻¹ *ᵥ y)

def matrixInProof_429 {R : Type*} [CommRing R] (r : ℕ) (t : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * t ^ ((l : ℕ) - i)

def matrixInProof_317 {R : Type*} [CommRing R] (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  match mulEqZero v with
  | some t => matrixInProof_429 r (t : R)
  | none => fun i j => if j = Fin.rev i then 1 else 0

def toSubmoduleAlg {R : Type*} [CommRing R] {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  matrixInProof_317 r v *ᵥ Z

def artinLSeriesFilter {κ r N : ℕ} (Y : Fin κ → Fin (r + 1) → ℤ) (Ξ : Fin κ → Fin (r + 1) → ZMod N) :
    Fin κ → Fin (r + 1) → ℤ :=
  fun k l => (N : ℤ) * Y k l + ((Ξ k l).val : ℤ)

end ArtinLSeries.Filter
