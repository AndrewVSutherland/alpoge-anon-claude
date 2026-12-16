import Mathlib
set_option autoImplicit false

namespace ProjectiveDynamics
open MvPolynomial

structure MvPolynomialIsHomogeneousAlgebraic (K : Type) [Field K] (δ : ℕ) where
  F : Fin 3 → MvPolynomial (Fin 3) K
  hom : ∀ i, (F i).IsHomogeneous δ
  wEqZero : ∀ x : Fin 3 → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {δ : ℕ}
noncomputable def MvPolynomialIsHomogeneousAlgebraic.arithmeticActionImpl (f : MvPolynomialIsHomogeneousAlgebraic K δ) (x : Fin 3 → K) : Fin 3 → K := fun i => eval x (f.F i)
def MvPolynomialIsHomogeneousAlgebraic.submoduleInProof_22 (f : MvPolynomialIsHomogeneousAlgebraic K δ) (x : Fin 3 → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticActionImpl^[n] x = c • f.arithmeticActionImpl^[m] x
def MvPolynomialIsHomogeneousAlgebraic.PderivGtCondition (f : MvPolynomialIsHomogeneousAlgebraic K δ) (x : Fin 3 → K) : Prop := ∃ (n : ℕ) (c : K), 0 < n ∧ f.arithmeticActionImpl^[n] x = c • x

def NumberFieldMvPolynomialCondition_9 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : MvPolynomialIsHomogeneousAlgebraic K δ),
  ∃ (G : MvPolynomial (Fin 3) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.submoduleInProof_22 x → eval x G = 0
def NumberFieldProjectivizationCondition_2 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : MvPolynomialIsHomogeneousAlgebraic K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.PderivGtCondition P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ
def NumberFieldProjectivizationCondition : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : MvPolynomialIsHomogeneousAlgebraic K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.submoduleInProof_22 P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ

end ProjectiveDynamics
