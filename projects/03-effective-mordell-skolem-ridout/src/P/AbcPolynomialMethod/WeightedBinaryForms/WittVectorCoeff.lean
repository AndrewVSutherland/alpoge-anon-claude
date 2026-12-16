module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem wittVectorCoeff_3 : PrimeEvalIdentityCondition := by
  intro p _ a b x f
  have hz : ∀ i : Fin 2, (wittVector_2 p (intermediateFieldAlgebraicClosure p) x i).coeff 0 = (x i : intermediateFieldAlgebraicClosure p) := fun i =>
    map_intCast (WittVector.constantCoeff (p := p) (R := intermediateFieldAlgebraicClosure p)) (x i)
  simp only [evalIdentity_38, supIdentity, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lo, ev, aeval_rename]
  rw [show (fun i => (x i : intermediateFieldAlgebraicClosure p)) = fun i => (wittVector_2 p (intermediateFieldAlgebraicClosure p) x (comapIffValuation i 0).1.1).coeff (comapIffValuation i 0).1.2 from
    funext fun i => (hz i).symm]
  rfl

end Arithmetic.Roth.WittDerivationOperator
