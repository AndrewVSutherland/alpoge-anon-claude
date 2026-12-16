import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

theorem grpOverNeZero_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : LtImpl r) :
    grpOver_2 p K r m y ≠ 0 := by
  have hvImpl : (aevalIdentity p (arithmeticInProof_2 r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) :=
    DepWittVectorTheory.aevalIdentityEqZero (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m))
  have hx : grpOver_2 p K r m y = (aevalIdentity p (arithmeticInProof_2 r m) K y).coeff 0 ^ p ^ (arithmeticInProof_2 r m y - 1) := by
    simp only [grpOver_2, grpOver, aeval_X]
  rw [hx, hvImpl]
  exact pow_ne_zero _ (X_ne_zero _)

theorem grpOverSubfield : PrimeSubfieldCondition_37 := by
  intro p _ r m g Pt succPos_3 h
  have h0 : (grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.coeffGt * grpOver_2 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m LtImpl.eighthPowerDifference) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (grpOverNeZero_4 p _ r m _) (grpOverNeZero_4 p _ r m _))
  exact mul_left_cancel₀ h0 h

end Arithmetic.A
