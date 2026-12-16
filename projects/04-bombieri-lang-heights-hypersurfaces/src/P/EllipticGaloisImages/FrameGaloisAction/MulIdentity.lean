module
public import P.EllipticGaloisImages.TorsionQExpansions.ExistsZMod2
public import P.EllipticGaloisImages.FrameGaloisAction.JInvInvariantNe
public import P.EllipticGaloisImages.FrameGaloisAction.DetIdentity

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem mulIdentity_494 (f : Frame W p L) (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (hp : 1000 ≤ p)
    (s t : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ f.S (s * t) a = ε • (f.S s ((t : L →+* L).comp a) * f.S t a) := by
  have hcomp : ((s * t : L ≃ₐ[ℚ] L) : L →+* L).comp a = (s : L →+* L).comp ((t : L →+* L).comp a) :=
    RingHom.ext fun x => rfl
  obtain ⟨hj0, hj1⟩ := jInvInvariantNe f hj hj' ((s : L →+* L).comp ((t : L →+* L).comp a))
  have hdetImpl : (f.S s ((t : L →+* L).comp a) * f.S t a).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (detNeZero_6 f _ _) (detNeZero_6 f _ _)
  refine existsZMod_10 (by omega) hj0 hj1 (detNeZero_6 f _ _) hdetImpl fun v _ => ?_
  have h1 := f.repIdentity_3 (s * t) a 0 v
  rw [AlgEquiv.mul_apply, f.repIdentity_3 t a 0 v, f.repIdentity_3 s _ 0, Matrix.mulVec_mulVec, hcomp] at h1
  have h2 := congrArg f.ι h1
  rw [f.hPeriodPairIdentity, f.hPeriodPairIdentity] at h2
  exact h2.symm

end Corollaries.LargeModPImage
