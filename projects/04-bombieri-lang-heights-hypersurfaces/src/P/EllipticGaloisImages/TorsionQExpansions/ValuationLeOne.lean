module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane
public import P.EllipticGaloisImages.TorsionQExpansions.ExistsZMod

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem valuationLeOne_41 (f : Frame W p L) (w : HeightOneSpectrum (𝓞 L))
    (hw : vAdd w (6 * p : L) = 0) (a : F →+* L) (hValuationLeOne_2 : 0 ≤ vAdd w (a (jInv W))) (k : Fin 3)
    {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) : w.valuation L (f.ξ a k v) ≤ 1 := by
  have hj : w.valuation L (a (jInv W)) ≤ 1 := by
    unfold vAdd at hValuationLeOne_2
    by_cases h0 : w.valuation L (a (jInv W)) = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at hValuationLeOne_2
      exact hValuationLeOne_2
  exact valuationLeOne_30 f.root hw (f.invariant a) hj (f.hPeriodPairIdentity a) k hvImpl

end Corollaries.LargeModPImage
