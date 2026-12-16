module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Dual.NumberFieldMvPolynomialCondition_12

def MatrixDenseRangeCondition : Prop := ∀ [Algebra AlgebraicClosureCarrier ℂ] (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < g → 0 < M →
  SiegelAlgebraMapCondition τ → (∀ z, expInProof_2 M τ z ≠ 0) → DenseRange (mapsToIdentity τ) →
  (∀ c, Differentiable ℂ fun z => expInProof_2 M τ z c) →
  idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M ≤
    Ideal.map (MvPolynomial.map (algebraMap AlgebraicClosureCarrier ℂ)) (idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M)

end Arithmetic.AbelianHeights.Dual.NumberFieldMvPolynomialCondition_12
