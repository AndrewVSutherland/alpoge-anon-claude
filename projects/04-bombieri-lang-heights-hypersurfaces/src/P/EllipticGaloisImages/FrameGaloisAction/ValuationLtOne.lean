module
public import P.EllipticGaloisImages.TorsionQExpansions.ValuationLeOne

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem valuationLtOne_73 (f : Frame W p L)
    (w : HeightOneSpectrum (𝓞 L)) (hw : vAdd w (6 * p : L) = 0) (s : L ≃ₐ[ℚ] L) (a : F →+* L)
    (hValuationLeOne_2 : 0 ≤ vAdd w (a (jInv W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (k : Fin 3) {v : Fin 2 → ZMod p}
    (hvImpl : v ≠ 0) :
    w.valuation L (f.ξ ((s : L →+* L).comp a) k (f.S s a *ᵥ v) - f.ξ a k v) < 1 := by
  have h := hs _ (valuationLeOne_41 f w hw a hValuationLeOne_2 k hvImpl)
  rwa [f.repIdentity_3] at h

end Corollaries.LargeModPImage
