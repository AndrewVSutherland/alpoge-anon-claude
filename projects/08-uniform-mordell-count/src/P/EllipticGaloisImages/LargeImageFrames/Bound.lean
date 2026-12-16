import P.SerreUniformityBounds.NonarchimedeanTorsion.Bound
import P.EllipticGaloisImages.LargeImageFrames.Corollaries

namespace Arithmetic.SubTranscendentalCondition.GroundNumberFieldCondition_7

open Corollaries Arithmetic.Variants.ModularFormHeights

theorem corollariesInProof_502 : NumberFieldWeierstrassCurveCondition_65 := corollariesInProof_249

theorem arithmeticInProof_295 : PrimeWeierstrassCurveCondition_27 := arithmeticVariants_20 hevenLatticeHdescHbasis

theorem boundInProof_8 (W : WeierstrassCurve ℚ) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hj : ¬ IsIntegral ℤ (jInv W)) (hp : p.Prime) (hB : bound 1 1 < p) : ZModMatrixCondition_2 W p :=
  boundInProof_5 W p hΔ (corollariesInProof_502.1 ℚ W hΔ hj) hp hB

end Arithmetic.SubTranscendentalCondition.GroundNumberFieldCondition_7
