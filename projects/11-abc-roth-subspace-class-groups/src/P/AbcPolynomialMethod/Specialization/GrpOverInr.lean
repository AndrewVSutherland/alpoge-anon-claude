import P.AbcPolynomialMethod.Specialization.Specialize

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def wittVector_19 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) :
    SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι :=
  (aevalIdentity p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

theorem wittVectorEqCoeff_2 {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [CommRing S] [CharP S p]
    (y : WittVector p S) : wittVector_19 p n S y = y.coeff 0 ^ p ^ (n - 1) :=
  rfl

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
