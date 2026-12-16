module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private theorem vAddNonneg {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ vAdd w (n : L) := by
  unfold vAdd
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

theorem vAddEqZero_8 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {x y : ℕ} (hy : y ≠ 0) (h : vAdd w ((x : L) * y) = 0) : vAdd w (x : L) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  · have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
    have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
    have hmul : vAdd w ((x : L) * y) = vAdd w (x : L) + vAdd w (y : L) := by
      unfold vAdd
      rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
        ((Valuation.ne_zero_iff _).2 hy'), neg_add]
    rw [hmul] at h
    have := vAddNonneg w x
    have := vAddNonneg w y
    omega

end Corollaries.LargeModPImage
