import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition3
import P.AbcPolynomialMethod.AllDegreesAbc.WittVectorTeichmuller

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity wittVector_5 aevalIdentityInl_3 depIdentity_18 coeffTruncatedWittVectorGt wittVectorGtToRingHom)

theorem subfieldAevalIdentity : PrimeSubfieldCondition_26 := by
  intro ι s n k τ p _ P x v _ hx hvImpl
  rw [show aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (fun l => aevalIdentity p (fun _ : ArithmeticCarrier ι Unit s => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl l) *
        wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n (zilberPinkHeightsIdentity n k τ l)) P from rfl, depIdentity_18]
  refine coeffTruncatedWittVectorGt (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := wittVectorGtToRingHom (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ zilberPinkHeightsIdentity n k τ l * WittVector.truncate n (x aevalIff_5) ^ zilberPinkHeightsIdentity n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, hvImpl, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ zilberPinkHeightsIdentity n k τ l := by
    calc b = (WittVector.truncate n v ^ zilberPinkHeightsIdentity n k τ l * WittVector.truncate n (x aevalIff_5) ^ zilberPinkHeightsIdentity n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ zilberPinkHeightsIdentity n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end Arithmetic.AllDegreesForm.WeightedHomogenization
