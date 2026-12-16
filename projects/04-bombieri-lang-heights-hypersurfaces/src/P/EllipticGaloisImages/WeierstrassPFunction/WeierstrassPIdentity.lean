module
public import P.EllipticGaloisImages.WeierstrassPFunction.DerivWeierstrassP
import P.EllipticGaloisImages.WeierstrassPFunction.LatticePeriodPair
import P.EllipticGaloisImages.WeierstrassPFunction.DifferentiableOnDerivWeierstrass
import P.EllipticGaloisImages.WeierstrassPFunction.LatticeZeroMem
import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem weierstrassPIdentity_9 (L : PeriodPair) {z t : ℂ} (hz : z ∉ L.lattice)
    (ht : t ∉ L.lattice) (hNeInProof : L.weierstrassP z ≠ L.weierstrassP t) :
    L.weierstrassP (z - t) - L.weierstrassP t =
      (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / (4 * (L.weierstrassP z - L.weierstrassP t)) +
        L.derivWeierstrassP z * L.derivWeierstrassP t /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) := by
  have hmt : -t ∉ L.lattice := fun h => ht (by simpa using neg_mem h)
  have hne' : L.weierstrassP z ≠ L.weierstrassP (-t) := by rwa [PeriodPair.weierstrassP_neg]
  have haddImpl := latticePeriodPair derivWeierstrassPDerivWeierstrass differentiableOnDerivWeierstrass
    latticeZeroMem L z (-t) hz hmt hne'
  rw [← sub_eq_add_neg] at haddImpl
  rw [haddImpl, derivWeierstrassPWeierstrassP_2, PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg]
  have hd : L.weierstrassP z - L.weierstrassP t ≠ 0 := sub_ne_zero.mpr hNeInProof
  have hz2 := L.derivWeierstrassP_sq z hz
  have ht2Impl := L.derivWeierstrassP_sq t ht
  field_simp
  linear_combination (2 : ℂ) * (hz2 + ht2Impl)

end Corollaries.LargeModPImage
