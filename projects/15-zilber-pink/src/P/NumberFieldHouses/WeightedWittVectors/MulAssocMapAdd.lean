import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace PrimeWittVectorCondition_14

theorem prodEqWittVector (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ v) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) *
        wittVector_14 p K r m g₀ θ v := by
  simp only [wittVector_16, wittVector_14, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, aevalIdentity_29,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end PrimeWittVectorCondition_14

theorem mulAssocMapAdd : PrimeWittVectorCondition_14 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [PrimeWittVectorCondition_14.prodEqWittVector, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) = t
  generalize aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring = b
  generalize aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
