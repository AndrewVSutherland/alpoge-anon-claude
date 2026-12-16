module
public import P.EllipticGaloisImages.JInvariantRadicals.PowIdentity
public import P.EllipticGaloisImages.JInvariantRadicals.PrimeZModCondition

@[expose] public section

namespace Corollaries

open PowerSeries

theorem mapSumCoeffCMul : PowerSeriesDerivativeCondition := by
  intro A _ ι s a k e u hk hu
  rw [derivativeInProof_13, powerSeriesIdentity_36]
  congr 1
  ext n
  simp only [map_sum, coeff_C_mul, powIdentity_397 (hk _) (hu _), coeff_mk,
    mul_neg, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end Corollaries
