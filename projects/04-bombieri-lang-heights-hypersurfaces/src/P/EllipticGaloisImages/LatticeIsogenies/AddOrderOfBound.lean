module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
public import P.EllipticGaloisImages.LatticeIsogenies.IsAlgebraic
public import P.EllipticGaloisImages.LatticeIsogenies.AffineMembership
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {W : WeierstrassCurve F}

private theorem existsAffineMembershipToAffine_2 {L : Type} [Field L] [IsAlgClosed L] (ι : L →+* ℂ)
    {W₀ : WeierstrassCurve L} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, toAffinePoint_11 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := affineMembership ι hx
  obtain ⟨y', rfl⟩ := affineMembership ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

private theorem mapZeroEq {E : Type} [Field E] (W₁ : WeierstrassCurve E)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure E →+* ℂ)
    (hι : (W₁.baseChange (AlgebraicClosure E)).map ι = W')
    (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (weierstrassCurve_33 : ∀ x, τ (ι x) = ι (g x)) (P : AlgebraMapCarrier W₁) :
    toAffinePoint_11 τ hτ (toAffinePoint_11 ι hι P) = toAffinePoint_11 ι hι (pointsAlgebraicClosure W₁ g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (pointsAlgebraicClosure W₁ g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular ι hι hxy
    obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, pointsAlgebraicClosure W₁ g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := existsToAffineNonsingular ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨weierstrassCurve_33 x, weierstrassCurve_33 y⟩

theorem addOrderOfIdentity_2 (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ)
    (hf : κ.comp f = σ) (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      toAffinePoint_11 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    ∃ T : AlgebraMapCarrier (W.map f), addOrderOf T = addOrderOf P ∧
      ∀ g, pointsAlgebraicClosure (W.map f) g T ∈ AddSubgroup.zmultiples T := by
  let L := AlgebraicClosure K
  let _ : Algebra K ℂ := κ.toAlgebra
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).toRingHom
  have hAlgebraMapNeRoot_2 : ι.comp (algebraMap K L) = κ := by
    ext a
    exact (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).commutes a
  have hρ : ((W.map f).baseChange L).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hAlgebraMapNeRoot_2, WeierstrassCurve.map_map, hf]
  have : CharZero L := ι.charZero
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  obtain ⟨T, hT⟩ : ∃ T, toAffinePoint_11 ι hρ T = P := by
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := isAlgebraicInProof_7 cRelationLinearCombination derivWeierstrassPDerivWeierstrass
        W σ hΔ hP hxy (addOrderOf_nsmul_eq_zero _)
      exact existsAffineMembershipToAffine_2 ι hρ hxy hx hy
  subst hT
  refine ⟨T, addOrderOf_injective _ (injectiveInProof_15 ι hρ) T |>.symm, fun g => ?_⟩
  obtain ⟨τ, hτ⟩ := existsToAlgebraFaithfulSMul ι (ι.comp (g : L →+* L))
  have hNormIdentity_14 : ∀ x, τ (κ x) = κ x := fun x => by
    rw [← hAlgebraMapNeRoot_2]
    simp only [RingHom.comp_apply, hτ]
    exact congrArg ι (g.commutes x)
  have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
    rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
    congr 1
    ext x
    exact hNormIdentity_14 (f x)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hstab τ hW hNormIdentity_14)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, injectiveInProof_15 ι hρ ?_⟩
  rw [map_zsmul, hk, mapZeroEq (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW
    (fun x => hτ x)]

theorem addOrderOfBound {B : ℕ → ℕ} (hB : NumberFieldWeierstrassCurveCondition_2 B) (hΔ : W.Δ ≠ 0) (hcmImpl : PeriodPairLatticeCondition_2 W)
    (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ) (hf : κ.comp f = σ) {m : ℕ} (hm : finrank ℚ K ≤ m)
    (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      toAffinePoint_11 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    addOrderOf P ≤ B m := by
  obtain ⟨T, hT, hTs⟩ := addOrderOfIdentity_2 hΔ σ f κ hf P hP hstab
  have hahnSeriesSingle_10 : (W.map f).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero f).2 hΔ
  have hAddOrderOf : PeriodPairLatticeCondition_2 (W.map f) := fun σ' L hL α hα =>
    hcmImpl (σ'.comp f) L (by rwa [WeierstrassCurve.map_map] at hL) α hα
  exact hT ▸ hB K (W.map f) T m hahnSeriesSingle_10 hAddOrderOf hm hTs

end Corollaries.LargeModPImage
