import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Height gap on `P^N`: for an endomorphism `f` of `P^N` of degree `δ ≥ 2` over a number field `K` and
`B = ack 7 (N + δ + [K:ℚ])`, every nonzero `x ∈ K^(N+1)` that is not preperiodic for `f` has
`1 < B · δ^B · ĥ_f(x)`, i.e. canonical height greater than `1 / (B · δ^B)`.
Here an endomorphism of `P^N` over `K` of degree `δ` is given by `N + 1` homogeneous forms of degree `δ` in
`N + 1` variables with no common zero over an algebraic closure of `K`, and the canonical height is
`ĥ_f(x) = lim h(f^n(x)) / δ^n`, with `h = Height.logHeight` (Mathlib's logarithmic height relative to `K`).
Proved in the source as `SmallPointsDescent.heightGap` (project 01). -/

namespace DynamicalHeightGap

section
open MvPolynomial

structure ProjectiveEndomorphism (K : Type) [Field K] (N δ : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K
  hom : ∀ i, (F i).IsHomogeneous δ
  no_common_zero : ∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N δ : ℕ}
noncomputable def ProjectiveEndomorphism.arithmeticActionImpl (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => eval x (f.F i)

def ProjectiveEndomorphism.IsPreperiodicPt (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticActionImpl^[n] x = c • f.arithmeticActionImpl^[m] x

noncomputable def ProjectiveEndomorphism.canon [NumberField K] (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Height.logHeight (f.arithmeticActionImpl^[n] x) / (δ : ℝ) ^ n

end

def HeightGap : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K), x ≠ 0 → ¬ f.IsPreperiodicPt x →
  1 < (ack 7 (N + δ + Module.finrank ℚ K) * δ ^ ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.canon x

def Statement : Prop := HeightGap

end DynamicalHeightGap
