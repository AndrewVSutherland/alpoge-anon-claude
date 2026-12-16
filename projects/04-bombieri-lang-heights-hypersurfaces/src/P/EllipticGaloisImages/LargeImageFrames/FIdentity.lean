module
public import P.EllipticGaloisImages.LargeImageFrames.Frame

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem pIdentity_37 {K : Type} [Field K] {E : WeierstrassCurve K}
    {P Q : E.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep ?_
  rcases P with _ | ⟨hP'⟩
  · exact absurd WeierstrassCurve.Affine.Point.zero_def.symm hP
  rcases Q with _ | ⟨hQ'⟩
  · exact absurd WeierstrassCurve.Affine.Point.zero_def.symm hQ
  simp only [WeierstrassCurve.Affine.Point.xRep_some] at h ⊢
  simpa using h

theorem fIdentity_38 {p : ℕ} {A : Type*} [AddCommGroup A]
    (f g : (Fin 2 → ZMod p) →+ A) (h : ∀ v, f v = g v ∨ f v = -g v) :
    f = g ∨ f = -g := by
  by_contra hNeInProof
  obtain ⟨h1, h2⟩ := not_or.mp hNeInProof
  obtain ⟨v, hvImpl⟩ := DFunLike.ne_iff.mp h1
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp h2
  rw [AddMonoidHom.neg_apply] at hw
  have hv' : f v = -g v := (h v).resolve_left hvImpl
  have hw' : f w = g w := (h w).resolve_right hw
  rcases h (v + w) with h3 | h3
  · rw [map_add, map_add, hv', hw'] at h3
    exact hvImpl (hv'.trans (add_right_cancel h3))
  · rw [map_add, map_add, hv', hw', neg_add] at h3
    exact hw (hw'.trans (add_left_cancel h3))

end Corollaries.LargeModPImage
