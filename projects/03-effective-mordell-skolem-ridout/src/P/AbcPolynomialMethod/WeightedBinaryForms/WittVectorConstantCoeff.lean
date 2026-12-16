module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem wittVectorConstantCoeff_7 : PrimeMvPolynomialCondition_7 := by
  intro p _ Φ
  have hu : ∀ i : Fin 2, WittVector.constantCoeff (aevalIdentity p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) i) = X (comapIffValuation i 0) := fun i => by
    show (aevalIdentity p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) i).coeff 0 = _
    simp [aevalIdentity, WittVector.coeff_mk, comapIffValuation]
  show WittVector.constantCoeff (aeval (aevalIdentity p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p)) Φ) = lo p (castRingHomInProof p Φ)
  induction Φ using MvPolynomial.induction_on with
  | C n => simp [lo, castRingHomInProof]
  | add f g hf hg => simp only [map_add, castRingHomInProof] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, castRingHomInProof, aeval_X, hu] at hf ⊢
    rw [hf]
    simp [lo]

end Arithmetic.Roth.WittDerivationOperator
