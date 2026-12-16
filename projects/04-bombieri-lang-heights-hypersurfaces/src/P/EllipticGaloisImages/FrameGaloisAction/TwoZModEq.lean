module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane
import P.EllipticGaloisImages.IsogenyMultipliers.RIdentity

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem twoZModEq (hp : p ≠ 2) {J J' g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJImpl : TraceZModCondition J) (hJ' : TraceZModCondition J') (hdetImpl : J'.det = J.det) (hgJ : g * J = J * g)
    (hMulIdentity_222 : g * J' = J' * g) (hg : ¬ ZModCondition_3 g) : J' = J ∨ J' = -J := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)
  have hDetIdentity_7 : J.det ≠ 0 := by simpa using hJImpl.2 0
  have hJs : ∀ c : ZMod p, J ≠ c • 1 := by
    rintro c rfl
    have htrImpl : c * 2 = 0 := by simpa [Matrix.trace_smul] using hJImpl.1
    have hc : c = 0 := (mul_eq_zero.mp htrImpl).resolve_right two
    apply hDetIdentity_7
    simp [hc]
  have hgs : ∀ c : ZMod p, g ≠ c • 1 := fun c hc => hg ⟨c, hc⟩
  obtain ⟨x, y, hxy⟩ := rEqAdd hJs hgJ
  obtain ⟨u, v, huv⟩ := rEqAdd hgs hMulIdentity_222.symm
  have hControlledTransformIdentity : J' = (u + v * x) • 1 + (v * y) • J := by
    rw [huv, hxy]
    module
  have htrImpl : (u + v * x) * 2 = 0 := by
    have := hJ'.1
    rw [hControlledTransformIdentity] at this
    simpa [Matrix.trace_add, Matrix.trace_smul, hJImpl.1] using this
  have hc : u + v * x = 0 := (mul_eq_zero.mp htrImpl).resolve_right two
  rw [hc, zero_smul, zero_add] at hControlledTransformIdentity
  have hw : (v * y) * (v * y) = 1 := by
    have := hdetImpl
    rw [hControlledTransformIdentity, Matrix.det_smul, Fintype.card_fin] at this
    have h1 : ((v * y) ^ 2 - 1) * J.det = 0 := by rw [sub_mul, this]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_right hDetIdentity_7
    rw [sub_eq_zero, sq] at h2
    exact h2
  rcases mul_self_eq_one_iff.mp hw with h | h
  · left
    rw [hControlledTransformIdentity, h, one_smul]
  · right
    rw [hControlledTransformIdentity, h, neg_one_smul]

end Corollaries.LargeModPImage
