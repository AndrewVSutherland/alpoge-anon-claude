import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveEndomorphisms
set_option autoImplicit false

namespace UniformBoundedness
open MvPolynomial

def MatrixDerivationCondition : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.canon x.rep ≤ 1}.encard ≤ B
def FilterExpCondition_3 : Prop := ∀ N δ d, 2 ≤ δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, x ≠ 0 → ¬ f.IsPreperiodicPt x → ε ≤ f.canon x
noncomputable def size {K : Type} [Field K] [NumberField K] {N δ : ℕ} (g : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) : ℝ :=
  Height.logHeight fun p : Fin (N + 1) × (Fin (N + 1) → Fin (δ + 1)) => (g.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
def LangImpl : Prop := ∀ N δ d, 1 ≤ N → 2 ≤ δ → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.arithmeticActionImpl^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : DynamicalSmallPoints.ProjectiveEndomorphism K N δ), (∀ y, g.arithmeticActionImpl (u.1.mulVec y) = u.1.mulVec (f.arithmeticActionImpl y)) ∧ c * (1 + size g) ≤ f.canon x

end UniformBoundedness
