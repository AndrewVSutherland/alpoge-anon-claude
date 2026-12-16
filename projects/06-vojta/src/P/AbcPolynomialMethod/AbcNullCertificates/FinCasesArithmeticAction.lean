module
public import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticMonicConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_27

theorem wittVectorIdentity_121 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end PrimeWittVectorCondition_27

theorem finCasesArithmeticAction : PrimeWittVectorCondition_27 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [finrankIdentityDep, matrixInProof_236, WittVectorDegrees.arithmeticActionImpl, WittVectorDegrees.coeffEqSupport, Matrix.mulVec, dotProduct, Pt.map, Fin.sum_univ_two]
  · simp [finrankIdentityDep, matrixInProof_236, WittVectorDegrees.arithmeticActionImpl, WittVectorDegrees.coeffEqSupport, Matrix.mulVec, dotProduct, Pt.map, Fin.sum_univ_two,
      PrimeWittVectorCondition_27.wittVectorIdentity_121]
    ring

end Arithmetic.BinaryForms.MonicCondition
