module
public import P.EllipticGaloisImages.LatticeIsogenies.Multipliers
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsAlgebraicClosure
public import P.EllipticGaloisImages.LatticeIsogenies.IsAlgebraic
public import P.EllipticGaloisImages.LatticeIsogenies.AffineMembership

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private theorem pointIdentity_4 {F : Type} [Field F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    (τ : ℂ →+* ℂ) (h : (W.map σ).map τ = W.map σ)
    (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (hg : ∀ x, ι (g x) = τ (ι x))
    (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point) :
    toAffinePoint_11 τ h (toAffinePoint_11 ι hW P) = toAffinePoint_11 ι hW (Point.map (W' := W) g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change toAffinePoint_11 τ h (toAffinePoint_11 ι hW 0) = toAffinePoint_11 ι hW (Point.map (W' := W) g 0)
    simp only [map_zero]
  · obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular ι hW hxy
    obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular τ h h₁
    obtain ⟨h₃, e₃⟩ := existsToAffineNonsingular ι hW
      ((W.toAffine.baseChange_nonsingular g.injective x y).mpr hxy)
    rw [e₁, e₂, Point.map_some, e₃]
    simp only [Point.some.injEq]
    exact ⟨(hg x).symm, (hg y).symm⟩

private theorem injectiveZeroMem (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition)
    {F : Type} [Field F] [NumberField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) {p : ℕ} (hp : p.Prime)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) :
    InjectiveRangeCondition_3 (W.map σ) p ((toAffinePoint_11 ι hW).comp e) := by
  refine ⟨(injectiveInProof_15 ι hW).comp he.1, ?_⟩
  rintro (_ | ⟨x, y, hxy⟩) hT
  · exact zero_mem _
  obtain ⟨hx, hy⟩ := isAlgebraicInProof_7 hU hF W σ hΔ hp.pos hxy hT
  obtain ⟨x₀, rfl⟩ := RingHom.mem_range.mp (affineMembership ι hx)
  obtain ⟨y₀, rfl⟩ := RingHom.mem_range.mp (affineMembership ι hy)
  have hxy' := hxy
  rw [← hW] at hxy'
  have h₀ := (((W.baseChange (AlgebraicClosure F)).toAffine.map_nonsingular ι.injective x₀ y₀).1
    hxy')
  obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular ι hW h₀
  have hP : toAffinePoint_11 ι hW (.some x₀ y₀ h₀) = .some (ι x₀) (ι y₀) hxy := e₁
  have hp₀ : p • (Point.some x₀ y₀ h₀ : (W.baseChange (AlgebraicClosure F)).toAffine.Point) = 0 :=
    injectiveInProof_15 ι hW (by rw [map_nsmul, hP, hT, map_zero])
  obtain ⟨a, ha⟩ := he.2 _ hp₀
  exact ⟨a, by rw [AddMonoidHom.comp_apply, ha, hP]⟩

theorem zModIdentity_97 (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (hValueNeZero_20 : W₂.Δ ≠ 0)
    (σ : F →+* ℂ) {p : ℕ} (hp : p.Prime) (h : IhCondition W₁ W₂ p) :
    ∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.map σ).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.map σ).toAffine.Point),
      InjectiveRangeCondition_3 (W₁.map σ) p e₁ ∧ InjectiveRangeCondition_3 (W₂.map σ) p e₂ ∧
      ∀ (τ : ℂ ≃+* ℂ) (h₁ : (W₁.map σ).map (τ : ℂ →+* ℂ) = W₁.map σ)
        (h₂ : (W₂.map σ).map (τ : ℂ →+* ℂ) = W₂.map σ), (τ : ℂ →+* ℂ).comp σ = σ →
        ∀ a b, toAffinePoint_11 (τ : ℂ →+* ℂ) h₁ (e₁ a) = e₁ b →
          toAffinePoint_11 (τ : ℂ →+* ℂ) h₂ (e₂ a) = e₂ b := by
  classical
  obtain ⟨e₁, e₂, hb₁, hb₂, hc⟩ := h
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hι : ι.comp (algebraMap F _) = σ := by
    ext x
    exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x
  have hW (W : WeierstrassCurve F) : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hι]
  refine ⟨(toAffinePoint_11 ι (hW W₁)).comp e₁, (toAffinePoint_11 ι (hW W₂)).comp e₂,
    injectiveZeroMem hU hF W₁ hΔ₁ σ ι (hW W₁) hp e₁ hb₁,
    injectiveZeroMem hU hF W₂ hValueNeZero_20 σ ι (hW W₂) hp e₂ hb₂, ?_⟩
  intro τ h₁ h₂ hτ a b hab
  obtain ⟨g, hg⟩ := existsAlgebraicClosure_2 σ ι hι τ hτ
  simp only [AddMonoidHom.comp_apply] at hab ⊢
  rw [pointIdentity_4 W₁ σ ι (hW W₁) _ h₁ g hg] at hab
  rw [pointIdentity_4 W₂ σ ι (hW W₂) _ h₂ g hg]
  exact congrArg _ (hc g a b (injectiveInProof_15 ι (hW W₁) hab))

end Corollaries
