import P.SpecialClosureComplexity.AlgebraicDependenceBounds.LamCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H
open MvPolynomial W V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)

def SubfieldIntermediateFieldCondition (e c : ℕ) : Prop := ∀ (r Q Q₁ w ν : ℕ) (B : ℝ) (t x : Fin e → ℂ) δ (b : Fin r → ℂ) (F : Subfield ℂ) (E : IntermediateField F ℂ)
  (q : Fin e → MvPolynomial (Fin e) subringInProof_16) (g : ℂ), Dual t δ → F = subfieldInProof_5 t ⊔ .closure (.range b) → (∀ i, SubmoduleMatrixCondition Q t (b i)) → FiniteDimensional F E →
  IsGalois F E → Module.finrank F E ∣ ν → (∀ j, x j ∈ E ∧ SubmoduleMatrixCondition Q₁ t (x j) ∧ ez x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧
    ∀ i, j < i → (q j).degreeOf i = 0) → submoduleInProof_23 q x B w g →
    (∀ O, InvariantKernel.MvPolynomialAevalCondition_7 t O → ((ν * Q.factorial ^ (r + 1)) ^ (e * w) : ℕ) * (g * (Matrix.of fun i j => δ i (x j)).det ^ w) ∈ O) ∧
      EvalGtNcardCondition t 2 (Real.exp B * (Q + Q₁ + 2) ^ (c * w)) (g * (Matrix.of fun i j => δ i (x j)).det ^ w)

end PureShimura.AlgebraicCoordinates.H
