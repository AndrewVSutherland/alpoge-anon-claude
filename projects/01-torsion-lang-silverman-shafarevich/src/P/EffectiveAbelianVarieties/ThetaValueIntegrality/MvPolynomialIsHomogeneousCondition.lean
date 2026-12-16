import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def intermediateFieldInProof_18 (κ : ℂ) (k : ℕ) (z : V (Fin h)) (l : (Fin h → ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * algebraicIndependentEqZero 1 (nNeValuation k l) (intermediateFieldInProof W) z

structure ComplexMatrixIntegralComplexData (v : V (Fin h) →ₗ[ℝ] V (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, mapsToIdentity W (v a) = M *ᵥ mapsToIdentity W a
  integral : ∀ l, ∃ m, v (weierstrassPIdentity l) = weierstrassPIdentity m

structure MvPolynomialIsHomogeneousCondition_5 (R : Subring ℂ) (r t : ℕ) (B : V (Fin h) → V (Fin h) → ℝ) (F : V (Fin h) → ℂ) : Prop where
  differentiableAtGtTop : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = ex (v a ⬝ᵥ mapsToIdentity W a) * f (mapsToIdentity W a)) ∧ ∀ a b, v a ⬝ᵥ mapsToIdentity W b = v b ⬝ᵥ mapsToIdentity W a + B a b
  period : ∀ l x, ex (B (r ^ 2 • weierstrassPIdentity l) x) * F (x + r ^ 2 • weierstrassPIdentity l) = ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (nNeValuation (r ^ i) l) ∈ R

end ExplicitAbelianVarieties
