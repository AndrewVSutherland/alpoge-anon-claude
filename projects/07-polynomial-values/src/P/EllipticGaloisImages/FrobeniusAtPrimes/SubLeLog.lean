module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem subLeLog_2 {K : Type} [Field K] [NumberField K] (x : K) : ht (x - 1728) ≤ ht x + Real.log 3456 := by
  have h1728 : ht (1728 : K) = Real.log 1728 := by
    have hc : (1728 : K) = ((1728 : ℤ) : K) := by norm_num
    rw [hc, natAbsBound]
    norm_num
  have differentiableOnEqExp : Real.log 1728 + Real.log 2 = Real.log 3456 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  calc ht (x - 1728) ≤ ht x + ht (1728 : K) + Real.log 2 := subLeLog x 1728
    _ = ht x + Real.log 3456 := by rw [h1728, add_assoc, differentiableOnEqExp]

end Corollaries
