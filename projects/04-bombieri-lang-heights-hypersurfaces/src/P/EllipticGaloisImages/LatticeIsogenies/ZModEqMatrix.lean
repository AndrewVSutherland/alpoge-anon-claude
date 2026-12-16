module
public import P.EllipticGaloisImages.LatticeIsogenies.Multipliers
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
public import P.EllipticGaloisImages.LatticeIsogenies.IsAlgebraic
public import P.EllipticGaloisImages.LatticeIsogenies.AffineMembership

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

private theorem existsAffineMembershipToAffine {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (ι : K →+* ℂ) {W₀ : WeierstrassCurve K} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, toAffinePoint_11 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := affineMembership ι hx
  obtain ⟨y', rfl⟩ := affineMembership ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

open scoped Classical in
private theorem pointIdentity_4 {F : Type} [Field F] (W : WeierstrassCurve F)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure F →+* ℂ)
    (hι : (W.baseChange (AlgebraicClosure F)).map ι = W')
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (weierstrassCurve_33 : ∀ x, τ (ι x) = ι (g x)) (P : AlgebraMapCarrier W) :
    toAffinePoint_11 τ hτ (toAffinePoint_11 ι hι P) = toAffinePoint_11 ι hι (pointsAlgebraicClosure W g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (pointsAlgebraicClosure W g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular ι hι hxy
    obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, pointsAlgebraicClosure W g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := existsToAffineNonsingular ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [Point.some.injEq]
    exact ⟨weierstrassCurve_33 x, weierstrassCurve_33 y⟩

theorem zModEqMatrix_3 (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {p : ℕ}
    (hp : p.Prime) (h : ZModMatrixCondition W p) :
    ∃ e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point, InjectiveRangeCondition_3 (W.map σ) p e ∧
      ∀ g : SL(2, ZMod p), ∃ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
        (τ : ℂ →+* ℂ).comp σ = σ ∧ ∀ v,
          toAffinePoint_11 (τ : ℂ →+* ℂ) h (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  classical
  let K := AlgebraicClosure F
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : K →+* ℂ := (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).toRingHom
  have hAlgebraMapIdentity_75 : ι.comp (algebraMap F K) = σ := by
    ext a
    exact (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).commutes a
  have hρ : (W.baseChange K).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hAlgebraMapIdentity_75]
  have : CharZero K := ι.charZero
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨e₀, ⟨he₀, hr₀⟩, hg₀⟩ := h
  refine ⟨(toAffinePoint_11 ι hρ).comp e₀, ⟨(injectiveInProof_15 ι hρ).comp he₀, ?_⟩, ?_⟩
  · rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := isAlgebraicInProof_7 hU hF W σ hΔ hp.pos hxy hT
      obtain ⟨P, hP⟩ := existsAffineMembershipToAffine ι hρ hxy hx hy
      have hpP : p • P = 0 :=
        injectiveInProof_15 ι hρ (by rw [map_nsmul, hP, map_zero]; exact hT)
      obtain ⟨v, hvImpl⟩ := hr₀ P hpP
      exact ⟨v, by simp [hvImpl, hP]⟩
  · intro g
    obtain ⟨g', hg'⟩ := hg₀ g
    obtain ⟨τ, hτ⟩ := existsToAlgebraFaithfulSMul ι (ι.comp (g' : K →+* K))
    have hRingHomIdentity_5 : (τ : ℂ →+* ℂ).comp σ = σ := by
      ext a
      rw [← hAlgebraMapIdentity_75]
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hτ]
      exact congrArg ι (g'.commutes a)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, hRingHomIdentity_5]
    refine ⟨τ, hW, hRingHomIdentity_5, fun v => ?_⟩
    simp only [AddMonoidHom.comp_apply]
    rw [pointIdentity_4 W ι hρ g' (τ : ℂ →+* ℂ) hW (fun x => hτ x), hg' v]

end Corollaries
