module
public import Mathlib

@[expose] public section

open Polynomial

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl

def supportSup_8 (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

def supportSup_6 {σ : Type} (f : MvPolynomial σ ℤ) : ℕ := f.support.sup fun a => (f.coeff a).natAbs

def maxInProof_25 : ℕ → ℕ → ℕ
  | 0, N => N
  | S + 1, N => max N (maxInProof_25 S ((N + 1) * N))

def factorialInProof_17 (D h : ℕ) : ℕ := 2 ^ D * (D + 1) * h

def factorialInProof_113 (m n h : ℕ) : ℕ := (m + n).factorial * h ^ (m + n)

noncomputable def supportLeCard (n D : ℕ) : MvPolynomial (Fin n) ℤ →+* ℤ[X] :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) fun i => X ^ (D + 1) ^ (i : ℕ))

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
