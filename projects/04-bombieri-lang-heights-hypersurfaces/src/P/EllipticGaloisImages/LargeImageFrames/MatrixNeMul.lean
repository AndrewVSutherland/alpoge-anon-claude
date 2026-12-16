module
public import P.EllipticGaloisImages.LargeImageFrames.WeierstrassCurvePrimeNumberFieldData
import P.EllipticGaloisImages.LargeImageFrames.DetNeMulVec
import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition
import P.EllipticGaloisImages.LatticeIsogenies.ExistsAlgebraicClosure

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private theorem weierstrassCurveAffine_3 {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    (W : WeierstrassCurve F) (f : A →ₐ[F] B) (P : (W.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f P).xRep 0 = f (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_one f).symm
  · rfl

private theorem mulEqZMod_2 {G : Type} [AddCommGroup G] {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ G) (he : Function.Injective e) (φ : G →+ G)
    (M J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : ∀ v, φ (e v) = e (M *ᵥ v)) (s : ℤˣ)
    (hs : ∀ a b, φ (e a) = e b → φ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)) :
    M * Jᵀ = ((s : ℤ) : ZMod p) • (Jᵀ * M) := by
  have key : ∀ a, (M * Jᵀ) *ᵥ a = (((s : ℤ) : ZMod p) • (Jᵀ * M)) *ᵥ a := by
    intro a
    have h1 := hs a (M *ᵥ a) (hM a)
    rw [hM, ← map_zsmul] at h1
    have h2 := he h1
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, h2, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Int.cast_smul_eq_zsmul]
  exact Matrix.toLin'.injective (LinearMap.ext fun a => by simpa only [Matrix.toLin'_apply] using key a)

private theorem wEqZero_12 {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) {w : Fin 2 → ZMod p} (hw : A *ᵥ w = 0) : w = 0 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul A hu, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero]

open Classical in
theorem matrixNeMul_2 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (hN : CorollariesCondition_9 W p) (σ₀ : F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ (W.map σ₀).toAffine.Point) (he : Function.Injective e)
    (hallImpl : ∀ T, p • T = 0 → T ∈ e.range)
    (hτ : ∀ k v, v ≠ 0 → periodPair_2 k p v τ = corollariesInProof_137 k (σ₀ W.c₄) (σ₀ W.c₆) (σ₀ W.b₂) ((e v).xRep 0)) :
    ∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), TraceZModCondition J ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (σ₀ x) = σ₀ x) →
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det ≠ 0 ∧ MulVecCondition σ τ τ S ∧
        (S * J = J * S ∨ S * J = -(J * S)) := by
  obtain ⟨e₀, J₁, ⟨he₀, hXRep_23⟩, ⟨htrImpl, hdetImpl⟩, hLtInProof_10⟩ := hN
  let _ : Algebra F ℂ := σ₀.toAlgebra
  let f : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : AlgebraMapCarrier W →+ (W.map σ₀).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f
  have hφ : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) f
  have sumSubtypeAddSumSubtype_2 : ∀ Q, (φ Q).xRep 0 = f (Q.xRep 0) := weierstrassCurveAffine_3 W f
  obtain ⟨P, hDetIdentity_10, hP⟩ := detNeMulVec p (φ.comp e₀) e (hφ.comp he₀) he hallImpl
  have hAsIdealIff : IsUnit P.det := isUnit_iff_ne_zero.mpr hDetIdentity_10
  have hPU : IsUnit P := P.isUnit_iff_isUnit_det.mpr hAsIdealIff
  have conj : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod p),
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
    intro A B
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left P _ hAsIdealIff]
  refine ⟨P * J₁ᵀ * P⁻¹, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P hAsIdealIff, Matrix.one_mul, Matrix.trace_transpose, htrImpl]
  · rw [Matrix.det_conj hPU, Matrix.det_transpose]
    exact hdetImpl
  have hσ' : (σ : ℂ →+* ℂ).comp σ₀ = σ₀ := RingHom.ext hσ
  obtain ⟨g, hg⟩ := existsAlgebraicClosure_2 σ₀ (f : AlgebraicClosure F →+* ℂ) f.comp_algebraMap σ hσ'
  have hgi : Function.Injective (pointsAlgebraicClosure W g) := WeierstrassCurve.Affine.Point.map_injective _
  obtain ⟨M, hMdet, hM⟩ :=
    detNeMulVec p ((pointsAlgebraicClosure W g).comp e₀) e₀ (hgi.comp he₀) he₀ hXRep_23
  obtain ⟨s, hs⟩ := hLtInProof_10 g
  have hMJ := mulEqZMod_2 e₀ he₀ (pointsAlgebraicClosure W g) M J₁ hM s hs
  refine ⟨P * M * P⁻¹, ?_, ?_, ?_⟩
  · rwa [Matrix.det_conj hPU]
  · intro k v
    obtain ⟨w, rfl⟩ : ∃ w, P *ᵥ w = v :=
      ⟨P⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hAsIdealIff, Matrix.one_mulVec]⟩
    have hCNeAdd : (P * M * P⁻¹) *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right P _ hAsIdealIff, Matrix.mulVec_mulVec]
    rw [hCNeAdd]
    by_cases hw : w = 0
    · subst hw
      simp only [Matrix.mulVec_zero, valueEqZero_210, map_zero]
    have hvImpl : P *ᵥ w ≠ 0 := fun h => hw (wEqZero_12 hDetIdentity_10 h)
    have hXRep_5 : P *ᵥ (M *ᵥ w) ≠ 0 := fun h =>
      hw (wEqZero_12 hMdet (wEqZero_12 hDetIdentity_10 h))
    rw [hτ k _ hvImpl, hτ k _ hXRep_5, ← hP, ← hP, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, sumSubtypeAddSumSubtype_2,
      sumSubtypeAddSumSubtype_2]
    have hgx : g ((e₀ w).xRep 0) = (e₀ (M *ᵥ w)).xRep 0 := by
      rw [← hM w, AddMonoidHom.comp_apply]
      exact (weierstrassCurveAffine_3 W (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₀ w)).symm
    refine (finCasesMapDivEq (σ : ℂ →+* ℂ) k _ _ _ _).trans ?_
    have h4 : (σ : ℂ →+* ℂ) (σ₀ W.c₄) = σ₀ W.c₄ := hσ _
    have h6Impl : (σ : ℂ →+* ℂ) (σ₀ W.c₆) = σ₀ W.c₆ := hσ _
    have h2 : (σ : ℂ →+* ℂ) (σ₀ W.b₂) = σ₀ W.b₂ := hσ _
    have hx : (σ : ℂ →+* ℂ) (f ((e₀ w).xRep 0)) = f ((e₀ (M *ᵥ w)).xRep 0) := by
      rw [← hgx]
      exact (hg _).symm
    rw [h4, h6Impl, h2, hx]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · left
      rw [conj, conj, hMJ, Units.val_one, Int.cast_one, one_smul]
    · right
      rw [conj, conj, hMJ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
        Matrix.mul_neg, Matrix.neg_mul]

end Corollaries.LargeModPImage
