import Mathlib

namespace ThetaCharacteristics.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def subringMvPolynomial (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def ofRealIdentity (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def mapsToIdentity (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ ofRealIdentity a.1 + ofRealIdentity a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def weierstrassPIdentity (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = weierstrassPIdentity l

def OpensDifferentiableAtToMulData (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) * f (mapsToIdentity Ω a)

noncomputable def algebraicIndependentEqZero (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def aevalIdentity_4 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def intermediateFieldInProof (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a) * aevalIdentity_4 Ω (mapsToIdentity Ω a)

abbrev toLexInProof (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def mvPolynomialEqAeval {m : ℕ} (b : toLexInProof n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def inlIdentity (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : toLexInProof n m) : ℂ :=
  algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) ((m : ℝ) • a)

noncomputable def periodPair (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : toLexInProof n m) : ℂ :=
  ex (ofRealIdentity (mvPolynomialEqAeval b).1 ⬝ᵥ (mapsToIdentity Ω (mvPolynomialEqAeval b) + (2 * m : ℂ) • z)) * aevalIdentity_4 Ω ((m : ℂ) • z + mapsToIdentity Ω (mvPolynomialEqAeval b))

def IsRatIsAlgebraicCondition (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end ThetaCharacteristics.K
