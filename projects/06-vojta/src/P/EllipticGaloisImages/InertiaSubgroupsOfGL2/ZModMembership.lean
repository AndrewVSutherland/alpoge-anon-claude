module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrassCurveAffine_13 {W : WeierstrassCurve F} (P : (W.baseChange L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := W) ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) P = P := by
  cases P <;> rfl

private lemma matrixOneMulVec {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) : WeierstrassCurveAffineCondition e 1 1 := by
  intro v
  rw [weierstrassCurveAffine_13, Matrix.one_mulVec]

private lemma weierstrassCurveAffine_9 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ τ : L ≃ₐ[F] L}
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : WeierstrassCurveAffineCondition e σ M)
    (hτ : WeierstrassCurveAffineCondition e τ N) : WeierstrassCurveAffineCondition e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) := by
    ext x
    rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private lemma zModMatrix_12 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {g : GL (Fin 2) (ZMod p)} (hσ : WeierstrassCurveAffineCondition e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    WeierstrassCurveAffineCondition e σ⁻¹ ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  intro v
  have hvImpl : v = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec
      (((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hc : ((σ⁻¹ : L ≃ₐ[F] L) : L →ₐ[F] L).comp (σ : L →ₐ[F] L) =
      ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) := by
    ext x
    exact σ.symm_apply_apply x
  conv_lhs => rw [hvImpl, ← hσ, WeierstrassCurve.Affine.Point.map_map, hc, weierstrassCurveAffine_13]

private lemma existsMatrixZMod_5 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ subgroupZMod_28 e) :
    ∃ σ : L ≃ₐ[F] L, WeierstrassCurveAffineCondition e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, matrixOneMulVec e⟩
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ⟩ := hx
    obtain ⟨τ, hτ⟩ := hy
    exact ⟨σ * τ, by rw [Units.val_mul]; exact weierstrassCurveAffine_9 hσ hτ⟩
  | inv x _ hx =>
    obtain ⟨σ, hσ⟩ := hx
    exact ⟨σ⁻¹, zModMatrix_12 hσ⟩

private lemma zModRange_2 {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e₀ e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W} (h₀ : InjectiveRangeCondition W p e₀)
    (he : Function.Injective e) : InjectiveRangeCondition W p e := by
  have hsub : ∀ f : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W,
      Set.range f ⊆ {T | p • T = 0} := by
    rintro f _ ⟨v, rfl⟩
    have hvImpl : p • v = 0 := by
      ext i
      simp
    simp only [Set.mem_ofPred_eq, ← map_nsmul, hvImpl, map_zero]
  have hRangeIdentity_43 : Set.range e₀ = {T | p • T = 0} :=
    Set.Subset.antisymm (hsub e₀) fun T hT => h₀.2 T hT
  have heq : Set.range e = {T | p • T = 0} := by
    refine Set.eq_of_subset_of_ncard_le (hsub e) ?_ (hRangeIdentity_43 ▸ Set.finite_range e₀)
    rw [← hRangeIdentity_43, Set.ncard_range_of_injective h₀.1, Set.ncard_range_of_injective he]
  refine ⟨he, fun T hT => ?_⟩
  have hT' : T ∈ Set.range e := by
    rw [heq]
    exact hT
  exact hT'

variable [NumberField F] [hL : NumberField L] [hSubmoduleLeM : FiniteDimensional F L] [IsGalois F L]
include hL hSubmoduleLeM

theorem zModMembership_4 (hTB : FInProof_2) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : 3 ≤ p) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (heImpl : ∀ T, p • T = 0 → T ∈ e.range) (h : ¬ ZModMatrixCondition W p) :
    ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ subgroupZMod_28 e := by
  have _ := heImpl
  have _ := hL
  have _ := hSubmoduleLeM
  intro hs
  apply h
  obtain ⟨e₀, he₀, -⟩ := hTB F W p hΔ hp
  let ι : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  refine ⟨(WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e,
    zModRange_2 he₀
      ((WeierstrassCurve.Affine.Point.map_injective (W' := W) ι).comp he), fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := existsMatrixZMod_5 (hs g)
  refine ⟨σ.liftNormal (AlgebraicClosure F), fun v => ?_⟩
  have hc : ((σ.liftNormal (AlgebraicClosure F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp ι = ι.comp (σ : L →ₐ[F] L) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  simp only [pointsAlgebraicClosure, AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hc]
  rw [← WeierstrassCurve.Affine.Point.map_map, hσ v]
  rfl

end Corollaries
