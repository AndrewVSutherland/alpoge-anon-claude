module
public import P.EllipticGaloisImages.LatticeIsogenies.Multipliers
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
public import P.EllipticGaloisImages.LatticeIsogenies.IsAlgebraic
public import P.EllipticGaloisImages.LatticeIsogenies.AffineMembership
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint2

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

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

theorem algebraicClosureToAlgebra (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {K : Type}
    [Field K] [NumberField K] (κ : K →+* ℂ) (f : F →+* K) (hf : κ.comp f = σ) {p : ℕ}
    (hp : p.Prime) {e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point}
    (he : InjectiveRangeCondition_3 (W.map σ) p e)
    (complexInProof_16 : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
      (∀ x, τ (κ x) = κ x) → ∃ c : ZMod p, ∀ v, toAffinePoint_11 (τ : ℂ →+* ℂ) h (e v) = e (c • v)) :
    ZModCondition_4 (W.map f) p := by
  classical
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
  have hex : ∀ T : (W.map σ).toAffine.Point, p • T = 0 → ∃ P, toAffinePoint_11 ι hρ P = T := by
    rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := isAlgebraicInProof_7 hU hF W σ hΔ hp.pos hxy hT
      exact existsAffineMembershipToAffine ι hρ hxy hx hy
  have hpvImpl : ∀ v : Fin 2 → ZMod p, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  choose g₀ hg₀ using fun v => hex (e v) (hpvImpl v)
  let e₀ : (Fin 2 → ZMod p) →+ AlgebraMapCarrier (W.map f) :=
    AddMonoidHom.mk' g₀ fun a b =>
      injectiveInProof_15 ι hρ (by rw [map_add, hg₀, hg₀, hg₀, map_add])
  have he₀ : ∀ v, toAffinePoint_11 ι hρ (e₀ v) = e v := hg₀
  refine ⟨e₀, ⟨fun a b hab => he.1 (by rw [← he₀, ← he₀, hab]), fun T hT => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, hvImpl⟩ := he.2 (toAffinePoint_11 ι hρ T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨v, injectiveInProof_15 ι hρ (by rw [he₀, hvImpl])⟩
  · obtain ⟨τ, hτ⟩ := existsToAlgebraFaithfulSMul ι (ι.comp (g : L →+* L))
    have hNormIdentity_14 : ∀ x, τ (κ x) = κ x := fun x => by
      rw [← hAlgebraMapNeRoot_2]
      simp only [RingHom.comp_apply, hτ]
      exact congrArg ι (g.commutes x)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
      congr 1
      ext x
      exact hNormIdentity_14 (f x)
    obtain ⟨c, hc⟩ := complexInProof_16 τ hW hNormIdentity_14
    refine ⟨c, fun v => injectiveInProof_15 ι hρ ?_⟩
    rw [← pointIdentity_4 (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW (fun x => hτ x), he₀, he₀, hc]

end Corollaries
