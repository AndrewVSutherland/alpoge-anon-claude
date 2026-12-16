module
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint3

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

noncomputable def toAffinePoint_11 (h : W.map f = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst h
  exact toAffinePoint_27 f

theorem existsToAffineNonsingular (h : W.map f = W') {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h' : W'.toAffine.Nonsingular (f x) (f y), toAffinePoint_11 f h (.some x y hxy) = .some _ _ h' := by
  subst h
  exact ⟨_, rfl⟩

theorem injectiveInProof_15 (h : W.map f = W') : Function.Injective (toAffinePoint_11 f h) := by
  subst h
  exact injectiveInProof_37 f

end Corollaries
