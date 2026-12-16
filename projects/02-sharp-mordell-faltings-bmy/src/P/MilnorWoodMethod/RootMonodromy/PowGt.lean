import P.MilnorWoodMethod.RootMonodromy.BirationalData

open Set

namespace Arithmetic.MilnorWood.RootMonodromy

variable {B : Type} [TopologicalSpace B] (A : TowerConstantsImpl B)

private theorem isCoveringMapInProof : IsCoveringMap A.π :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr A.principal.covering

private theorem continuousIdentity_11 {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {f : Y → B} (hf : Continuous f) (y₀ : Y) (z₀ : A.Z)
    (h : A.π z₀ = f y₀) : ∃ F : Y → A.Z, Continuous F ∧ (∀ y, A.π (F y) = f y) ∧ F y₀ = z₀ := by
  obtain ⟨F, ⟨h0, hF⟩, -⟩ :=
    (isCoveringMapInProof A).existsUnique_continuousMap_lifts ⟨f, hf⟩ y₀ z₀ h
  exact ⟨F, F.continuous, fun y => congrFun hF y, h0⟩

private theorem eqOfCompEqEq {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {F₁ F₂ : Y → A.Z} (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h : ∀ y, A.π (F₁ y) = A.π (F₂ y))
    (y₀ : Y) (h₀ : F₁ y₀ = F₂ y₀) : F₁ = F₂ :=
  (isCoveringMapInProof A).eq_of_comp_eq h₁ h₂ (funext h) y₀ h₀

private theorem iccLeRfl (g : A.G) {x : ℝ → B} (hx : Continuous x) {γ : ℝ → A.Z}
    (hγ : ContinuousOn γ (Icc 0 (2 * Real.pi))) (hπ : ∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ)
    (hg : γ (2 * Real.pi) = g • γ 0) : ContinuousCondition A x g := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have h2 : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  obtain ⟨F, hF, hHconn, hF0⟩ := continuousIdentity_11 A hx 0 (γ 0) (hπ 0 h0)
  have heq : EqOn F γ (Icc 0 (2 * Real.pi)) :=
    (isCoveringMapInProof A).eqOn_of_comp_eqOn isPreconnected_Icc hF.continuousOn hγ
      (fun θ hθ => by simp only [Function.comp_apply, hHconn, hπ θ hθ]) h0 hF0
  exact ⟨F, hF, hHconn, by rw [heq h2, hg, hF0]⟩

private theorem powGt_77 (g : A.G) {x : ℝ → B} (hper : Function.Periodic x (2 * Real.pi))
    (hl : ContinuousCondition A x g) (ω : ℝ) (n : ℕ) : ContinuousCondition A (fun θ => x (ω + n * θ)) (g ^ n) := by
  obtain ⟨γ, hγ, hπ, hg⟩ := hl
  have hshift : (fun θ => γ (θ + 2 * Real.pi)) = fun θ => g • γ θ := by
    refine eqOfCompEqEq A (hγ.comp (continuous_id.add continuous_const)) ((A.principal.cont g).comp hγ)
      (fun θ => ?_) 0 (by simpa using hg)
    simp only [A.principal.inv, hπ, hper θ]
  have hpowImpl : ∀ (m : ℕ) (θ : ℝ), γ (θ + m * (2 * Real.pi)) = g ^ m • γ θ := by
    intro m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      have := congrFun hshift (θ + m * (2 * Real.pi))
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, this, ih, pow_succ', mul_smul]
  refine ⟨fun θ => γ (ω + n * θ), hγ.comp (continuous_const.add (continuous_const.mul continuous_id)),
    fun θ => hπ _, ?_⟩
  simp only [mul_zero, add_zero]
  rw [← hpowImpl n ω]

private theorem continuousIdentityContinuousGt (g : A.G) {x : ℝ × ℝ → B} (hx : Continuous x)
    (shrinkInProof : ∀ t, x (2 * Real.pi, t) = x (0, t)) (hl : ContinuousCondition A (fun θ => x (θ, 0)) g) :
    ContinuousCondition A (fun θ => x (θ, 1)) g := by
  obtain ⟨γ, hγ, hπ, hg⟩ := hl
  obtain ⟨F, hF, hHconn, hF0⟩ := continuousIdentity_11 A hx (0, 0) (γ 0) (hπ 0)
  have hPrincipal_3 : (fun θ => F (θ, 0)) = γ :=
    eqOfCompEqEq A (hF.comp (Continuous.prodMk_left 0)) hγ (fun θ => by rw [hHconn, hπ]) 0 hF0
  have hCardBound_12 : (fun t => F (2 * Real.pi, t)) = fun t => g • F (0, t) := by
    refine eqOfCompEqEq A (hF.comp (Continuous.prodMk_right _))
      ((A.principal.cont g).comp (hF.comp (Continuous.prodMk_right _))) (fun t => ?_) 0 ?_
    · simp only [A.principal.inv, hHconn, shrinkInProof]
    · rw [congrFun hPrincipal_3 (2 * Real.pi), hg, hF0]
  exact ⟨fun θ => F (θ, 1), hF.comp (Continuous.prodMk_left 1), fun θ => hHconn _,
    congrFun hCardBound_12 1⟩

theorem powGt_29 : TopologicalSpaceTowerConstants := by
  intro B _ A g
  refine ⟨fun x hx => ⟨fun γ hγ hπ hg => iccLeRfl A g hx hγ hπ hg,
    fun hper hl ω n => powGt_77 A g hper hl ω n⟩,
    fun x hx shrinkInProof hl => continuousIdentityContinuousGt A g hx shrinkInProof hl⟩

end Arithmetic.MilnorWood.RootMonodromy
