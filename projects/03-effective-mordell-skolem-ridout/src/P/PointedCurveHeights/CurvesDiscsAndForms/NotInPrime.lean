import Mathlib

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl

structure MvPolynomialPolynomialConstBallData (R : Type) [CommRing R] (g : ℕ) where
  cardLeDistBound : Finset ℕ
  f : ℕ → R⸨X⸩

namespace MvPolynomialPolynomialConstBallData
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g)

def c (j : ℕ) (w : ℤ) : R := (C.f j).coeff (w - j)

def ring : Subalgebra R R⸨X⸩ := Algebra.adjoin R (Set.range C.f)

structure IsAdmissibleImpl : Prop where
  card : C.cardLeDistBound.card = g
  range : ∀ i ∈ C.cardLeDistBound, 1 ≤ i ∧ i < 2 * g
  one : C.f 0 = 1
  zero : ∀ j ∈ C.cardLeDistBound, C.f j = 0
  mvPolynomialEqCoeff : ∀ j ∉ C.cardLeDistBound, ∀ i ∉ C.cardLeDistBound, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0
  mul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)

def map (ρ : R →+* R') : MvPolynomialPolynomialConstBallData R' g := ⟨C.cardLeDistBound, fun j => (C.f j).map ρ⟩

def OrderTacticData (μ : Rˣ) (C' : MvPolynomialPolynomialConstBallData R g) : Prop := C'.cardLeDistBound = C.cardLeDistBound ∧ ∀ j w, C'.c j w = (μ ^ w : Rˣ) * C.c j w

def ValuationSubringMvPolynomial : Prop := ∀ j, ∀ w < 0, C.c j w = 0

def top : ℕ := C.cardLeDistBound.sup id

def SubMatrixLowRelEqCases : Prop := C.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ h < 2 * g, h ∉ C.cardLeDistBound → (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ)) = 0

def conjIdentity (i : ℕ) (y : R⸨X⸩) : R := y.coeff (-(i : ℤ)) - ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))

def arithmeticEqMvPolynomial : R := (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.cardLeDistBound} => C.conjIdentity C.top (HahnSeries.single
  (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1)))).det

end MvPolynomialPolynomialConstBallData

variable {R : Type} [CommRing R] {g : ℕ}

def CoeffCondition_2 (k : ℕ) (y : R⸨X⸩) : Prop := y.coeff (-(k : ℤ)) = 1 ∧ ∀ n < -(k : ℤ), y.coeff n = 0

def CoeffCondition_4 (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop := ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
  (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n

def MvPolynomialPolynomialConstBallData.subsemiringDep (C C' : MvPolynomialPolynomialConstBallData R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  CoeffCondition_4 μ Φ ∧ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring

def MvPolynomialPolynomialConstBallData.notInPrime (C : MvPolynomialPolynomialConstBallData R g) : Prop := ∃ T : R⸨X⸩, CoeffCondition_2 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ C.ring

def rangeIccInProof (g : ℕ) : Finset (ℕ × ℤ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(2 * g : ℤ)) ((4 * g + 2) ^ 2)

def icc_3 (g : ℕ) : Finset (ℕ × ℤ) := Finset.Icc (2 * g) (4 * g + 1) ×ˢ Finset.Icc (1 : ℤ) ((4 * g + 2) ^ 2)

end Arithmetic.MilnorWood.GenusImpl
