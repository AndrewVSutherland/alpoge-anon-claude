module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R : Type} [CommRing R]

def arithmeticGt_5 (u : R[X][Y]) : R[X][Y] :=
  Bivariate.swap (derivative (Bivariate.swap u))

def arithmeticGt_4 (G u : R[X][Y]) : R[X][Y] :=
  derivative G * arithmeticGt_5 u - arithmeticGt_5 G * derivative u

def arithmeticGt (G d a : R[X][Y]) : R[X][Y] :=
  d * arithmeticGt_4 G a - a * arithmeticGt_4 G d

abbrev ArithmeticCarrier_4 (d : ℕ) : Type := {q : Fin (d + 1) × Fin (d + 1) // q.1.val + q.2.val ≤ d}

def arithmeticGt_3 {d : ℕ} (A : ArithmeticCarrier_4 d → R) : R[X][Y] :=
  ∑ q : ArithmeticCarrier_4 d, monomial q.1.2.val (monomial q.1.1.val (A q))

def coeffInProof_6 (d : ℕ) (u : R[X][Y]) (q : ArithmeticCarrier_4 d) : R :=
  (u.coeff q.1.2.val).coeff q.1.1.val

def arithmeticGt_6 {n : ℕ} (A : ArithmeticCarrier_4 n → R) : R[X][Y] :=
  Y ^ n + arithmeticGt_3 fun q => if q.1.2.val < n then A q else 0

def CoeffCondition_9 {α : Type} [DecidableEq α] {d : ℕ} (L : α → ArithmeticCarrier_4 d → R) (v : α → R[X][Y]) : Prop :=
  ∀ a b, ∑ q, L a q * coeffInProof_6 d (v b) q = if a = b then 1 else 0

def arithmeticPolynomial (R : Type) [CommRing R] (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) : R[X][Y] :=
  monomial a.2.val (monomial a.1.val 1)

end Arithmetic.CurveReduction
