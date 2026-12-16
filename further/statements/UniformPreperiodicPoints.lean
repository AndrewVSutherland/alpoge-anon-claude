import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Uniform bound for preperiodic points on `P^N`: an endomorphism `f` of `P^N` of degree `δ ≥ 2` over a number
field `K` has at most `ack 7 (N + δ + [K:ℚ])` preperiodic points in `P^N(K)`, independently of the coefficients
of `f` and of the discriminant of `K`.
Here an endomorphism of `P^N` over `K` of degree `δ` is given by `N + 1` homogeneous forms of degree `δ` in
`N + 1` variables with no common zero over an algebraic closure of `K`; `x` is preperiodic
when `f^n(x) = c · f^m(x)` for some `m < n` and `c ∈ K`.
Proved in the source as `SmallPointsDescent.uniform` (project 01). -/

namespace UniformPreperiodicPoints

section
open MvPolynomial

structure ProjectiveEndomorphism (K : Type) [Field K] (N δ : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K
  hom : ∀ i, (F i).IsHomogeneous δ
  no_common_zero : ∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N δ : ℕ}
noncomputable def ProjectiveEndomorphism.arithmeticActionImpl (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => eval x (f.F i)

def ProjectiveEndomorphism.IsPreperiodicPt (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticActionImpl^[n] x = c • f.arithmeticActionImpl^[m] x

end

def Uniform : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | f.IsPreperiodicPt x.rep}.encard ≤ (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)

def Statement : Prop := Uniform

end UniformPreperiodicPoints
