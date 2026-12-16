import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LocalResolutionData

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard

def polynomialInProof_7 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G

def PrimeMvPolynomialCondition_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (ResidueGeometry.PrimeFieldClosure p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (rangeCoeff G 0 1) →
    ∀ (wittVectorSubfield_16 : WittVector p (ResidueGeometry.PrimeFieldClosure p)) (u w : Polynomial (WittVector p (ResidueGeometry.PrimeFieldClosure p))),
        IsUnit wittVectorSubfield_16 →
      u * polynomialInProof_7 G + w * Polynomial.derivative (polynomialInProof_7 G) = Polynomial.C wittVectorSubfield_16 →
      ∃ θ : Fin q → WittVector p (ResidueGeometry.PrimeFieldClosure p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (rangeCoeff G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

end Arithmetic.BinaryForms
