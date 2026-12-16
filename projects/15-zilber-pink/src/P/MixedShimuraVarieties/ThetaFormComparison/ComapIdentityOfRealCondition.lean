import P.MixedShimuraVarieties.MixedShimuraData.BijOnConnectedComponentIn

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura SubmoduleFinAttributeCandData
def mvPolynomialInProof_9 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := MvPolynomial.eval (fun p => F p.1 p.2) s
def IsAlgClosedMvPolynomialCondition_2 : Prop := MvPolynomialSubringCondition_3 fun n D μ₀ g r B _ e => ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (complexDimension D μ₀)) ℂ), 0 < q ∧
  (∀ (F : Matrix _ _ ℂ) (u : FlipCondition (complexDimension D μ₀) ℂ), mvPolynomialInProof_9 s (F * u) = u.det ^ q * mvPolynomialInProof_9 s F) ∧ ∀ μ F, IsFrame D μ₀ μ F → mvPolynomialInProof_9 s (of F) ≠ 0 ∧
    ∀ (γ : memPts n) (β : SiegelModularVarieties.submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), OptimalSubvarieties.baseVarInProof β → PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ →
      e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelModularVarieties.derivationInProof β.1 = SiegelModularVarieties.derivationInProof β.1 * e.ρ x) →
      ∀ μ' ∈ hermitianDomain D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = valuationStrictBound β δ (e.σ μ') ∧
        mvPolynomialInProof_9 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (SiegelModularVarieties.den β.1 (e.σ μ').1).det *
          B.D.castGt (δ.1.map (Int.cast : ℤ → ℂ)) (e.σ μ').2 ^ q = mvPolynomialInProof_9 s (of F)
def CharZeroIntermediateFieldCondition_7 : Prop := MvPolynomialSubringCondition_3 fun n D μ₀ g r B _ e => ∀ μ₁ ∈ hermitianDomain D μ₀,
  (∀ F F', IsFrame D μ₀ μ₁ F → IsFrame D μ₀ μ₁ F' → ∃ u : FlipCondition (complexDimension D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u) ∧
  ∃ L : Matrix (Fin n) (Fin (complexDimension D μ₀)) (MvPolynomial (OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n) ℂ),
    IsFrame D μ₀ μ₁ (L.map (MvPolynomial.eval (contDiffAtEqFderiv (e.σ μ₁))) :) ∧ ∀ μ ∈ hermitianDomain D μ₀,
      (ad D.L ℂ μ)ᵀ * L.map (MvPolynomial.eval (contDiffAtEqFderiv (e.σ μ))) = -L.map (MvPolynomial.eval (contDiffAtEqFderiv (e.σ μ)))
def ComapIdentityOfRealCondition : Prop := MvPolynomialSubringCondition_3 fun n D μ₀ g r B _ e => ∃ (l : SiegelModularVarieties.matrixSymplecticGroup (g + r) ℂ × MatrixMvPolynomialCondition B.D.n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (C : ℝ), ∀ μ ∈ hermitianDomain D μ₀,
  μ = l (OptimalSubvarieties.grImpl (e.σ μ).1, comapIdentity (e.σ μ).2) ∧ ∃ a t, ArithmeticActionCondition_2 D μ₀ a ∧ t ∈ grImpl D.L D.w ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • comapIdentity t ∧
    ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(OptimalSubvarieties.ssImpl (e.σ μ).1 i j).im|) ∧ ∀ F, IsFrame D μ₀ μ₀ F → IsFrame D μ₀ (a.map ofReal *ᵥ μ₀)
      ((a⁻¹.map ofReal)ᵀ * of F :) ∧ IsFrame D μ₀ μ ((1 + ad D.L ℂ (-(I • comapIdentity t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :)
end MixedShimura
