import Mathlib
set_option autoImplicit false

namespace DynamicalSmallPoints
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

def NumberFieldMvPolynomialCondition_29 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → (c * Module.finrank ℚ K ^ κ : ℕ) * f.canon x ≤ 1 → eval x G = 0
def NumberFieldMvPolynomialCondition_90 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.IsPreperiodicPt x → eval x G = 0

end DynamicalSmallPoints
