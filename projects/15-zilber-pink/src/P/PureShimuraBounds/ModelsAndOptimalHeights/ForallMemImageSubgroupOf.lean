import P.PureShimuraBounds.AlgebraicPointConditions.QuotientGroupBdd

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEqDivIffTheory.IsHomogeneousMaxSizeTheory
open Matrix PureShimura SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory B.subringInProof_13 MvPolynomial
variable {D : Dt} {Γ Λ : Subgroup (memPts D.n)} {k j r : ℕ} {f : FrameMatrix D.L D.y₀ → ℂ} {θ : Fin r → FrameMatrix D.L D.y₀ → ℂ} {J J' : MatrixMvPolynomialCondition D.n ℝ}
  {B B' : FrameMatrix D.L D.y₀}
variable (Γ k) in
def toAffinePoint_9 : Submodule ℂ (FrameMatrix D.L D.y₀ → ℂ) where
  carrier := {f | IsForm D.L D.y₀ Γ k f}
  add_mem' := isForm_4
  zero_mem' := yEqZero
  smul_mem' := fun c f h => by
    have := isForm (f := fun _ => c) (k := 0) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖c‖ ^ 2, fun _ _ _ => by simp⟩ h
    rw [zero_add] at this
    exact this
theorem valuationLeOne_2 (l : Λ ≤ Γ) (h : IsForm D.L D.y₀ Γ k f) : IsForm D.L D.y₀ Λ k f := ⟨h.1, h.2, fun γ u => h.3 γ (l u), h.4⟩
theorem isFormGtEval_2 (h : ∀ i, IsForm D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    IsForm D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, P.coeff m • ∏ i ∈ m.support, θ i ^ m i from funext fun B => by simp [eval_eq]]
  refine (toAffinePoint_9 Γ (k * j)).sum_mem fun m u => (toAffinePoint_9 Γ _).smul_mem _ ?_
  rw [← show ∑ i ∈ m.support, m i = j from by_contra fun z => mem_support_iff.1 u (p.coeff_eq_zero z), Finset.mul_sum]
  exact minpolyEqAevalIdentity _ fun i => isForm_3 (h i) _
def CanonicalHeightsSubMembership (f : FrameMatrix D.L D.y₀ → ℂ) (J : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ B, IsFrame D.L D.y₀ J B → f B = 0
theorem finiteDimensionalNeIsIntegral (lv : F.CanonicalHeightsImpl) (l : Λ ≤ Γ) (g : Γ ≤ D.subMembership 1) (h : (Λ.subgroupOf (D.subMembership 1)).FiniteIndex) : DimCondition D.L D.y₀ Γ :=
  ⟨fun _ u => mvPolynomialInProof_2.subgroupEquiv_2 lv (g u), _, Set.finite_range fun q : D.subMembership 1 ⧸ Λ.subgroupOf (D.subMembership 1) => q.out.1, fun γ u =>
    ⟨_, ⟨(⟨γ, mvPolynomialInProof_2.subMembershipMembership lv u⟩ : D.subMembership 1), rfl⟩, l (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))⟩⟩
theorem fin (lv : F.CanonicalHeightsImpl) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : PureShimuraBounds.B.GaussianRealDistCondition) (a : DimCondition D.L D.y₀ Γ) {ι : Type} (g : ι → FrameMatrix D.L D.y₀ → ℂ)
    (h : ∀ i, ∃ k, IsForm D.L D.y₀ Γ k (g i)) : ∃ s : Set ι, s.Finite ∧ ∀ J ∈ D.X, (∀ i ∈ s, CanonicalHeightsSubMembership (g i) J) → ∀ i, CanonicalHeightsSubMembership (g i) J := by
  obtain ⟨_, ⟨s, u, rfl⟩, m⟩ := (evalEqOne D Γ a).1.wf ((fun s : Set ι => {J ∈ D.X | ∀ i ∈ s, CanonicalHeightsSubMembership (g i) J}) '' {s | s.Finite})
    ⟨_, ∅, Set.finite_empty, rfl⟩ (Set.forall_mem_image.2 fun s _ => (isHomogeneousIdentity D Γ (fun γ u => mvPolynomialInProof_2.subMembershipMembership lv (a.1 γ u)) _).1
      ⟨g '' s, Set.forall_mem_image.2 fun i _ => h i, Set.ext fun J => and_congr_right fun _ =>
        ⟨fun z => Set.forall_mem_image.2 z, fun z i v => z _ ⟨i, v, rfl⟩⟩⟩)
  exact ⟨s, u, fun J x y i => (m ⟨insert i s, u.insert i, rfl⟩ (fun _ z => ⟨z.1, fun i v => z.2 i (.inr v)⟩) ⟨x, y⟩).2 i (.inl rfl)⟩
variable (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition)
include fr
theorem starIdentity (u : IsFrame D.L D.y₀ J B) (v : IsFrame D.L D.y₀ J B') (k : ℕ) : ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ f, IsForm D.L D.y₀ Γ k f → f B' = s * f B := by
  obtain ⟨B₀, T, d, _, -, -, -, h⟩ := fr D
  obtain ⟨w, finsuppStrictBound, w1Impl, -⟩ := ((h J u.1).2.2.2.2.2 B u).2
  obtain ⟨w', w2Impl, submoduleExpSym, -⟩ := ((h J u.1).2.2.2.2.2 B' v).2
  refine ⟨w.det ^ k / w'.det ^ k, div_ne_zero (pow_ne_zero k finsuppStrictBound) (pow_ne_zero k w2Impl), fun Γ f a => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k w2Impl), mul_comm (w.det ^ k)]
  exact ((congrArg (f · * _) submoduleExpSym).trans (a.wt _ _ (h J u.1).1 w' w2Impl)).trans ((congrArg (f · * _) w1Impl).trans (a.wt _ _ (h J u.1).1 w finsuppStrictBound)).symm
variable (h : ∀ i, IsForm D.L D.y₀ Γ k (θ i))
include h
theorem fderivIdentity_21 (u : IsFrame D.L D.y₀ J B) {x} : x ∈ cone D.L D.y₀ θ {J} ↔ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B :=
  ⟨by
    rintro ⟨_, rfl, B', v, s, s0, rfl⟩
    obtain ⟨t, t0, e⟩ := starIdentity fr u v k
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by rw [e Γ _ (h i), mul_assoc]⟩, fun e => ⟨J, rfl, B, u, e⟩⟩
theorem indicatorIdentityMembership (σ : ℂ ≃+* ℂ) (u : IsFrame D.L D.y₀ J B) (v : IsFrame D.L D.y₀ J' B') {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, σ (θ i B) = s * θ i B') :
    (σ ∘ ·) '' cone D.L D.y₀ θ {J} = cone D.L D.y₀ θ {J'} := Set.ext fun x => by
  simp only [Set.mem_image, fderivIdentity_21 fr h u, fderivIdentity_21 fr h v]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, t0, rfl⟩, rfl⟩
    exact ⟨σ t * s, mul_ne_zero (by simpa using t0) s0, funext fun i => by simp [e, mul_assoc]⟩
  · rintro ⟨t, t0, rfl⟩
    exact ⟨_, ⟨σ.symm (t * s⁻¹), by simp [t0, s0], rfl⟩, funext fun i => by simp [e, mul_assoc, s0]⟩
end PureShimuraBounds.SubgroupEqDivIffTheory.IsHomogeneousMaxSizeTheory
