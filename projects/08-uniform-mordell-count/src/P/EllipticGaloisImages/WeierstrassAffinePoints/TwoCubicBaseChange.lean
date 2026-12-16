module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

theorem twoCubicBaseChange : WeierstrassCurveBaseChangeCondition := by
  classical
  intro F K K' _ _ _ _ _ W f p T
  have hc (x : K) : twoCubic (W.baseChange K') (f x) = f (twoCubic (W.baseChange K) x) := by
    simp [twoCubic, baseChange, map_ofNat]
  have hx (P : (W.baseChange K).toAffine.Point) :
      (Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
    cases P
    exacts [(map_one f).symm, rfl]
  have hk (k : ℕ) : twoCubic (W.baseChange K') ((k • Affine.Point.map (W' := W) f T).xRep 0) =
      f (twoCubic (W.baseChange K) ((k • T).xRep 0)) := by
    rw [← map_nsmul, hx, hc]
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by simp [baseChange]
  simp only [icoTwoCubic, map_div₀, map_pow, map_prod, hk, hΔ]

end Corollaries
