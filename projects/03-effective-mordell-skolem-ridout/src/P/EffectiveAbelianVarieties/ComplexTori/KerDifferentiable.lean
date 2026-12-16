import P.EffectiveAbelianVarieties.ComplexTori.HomExtOfCompEq
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData
import P.EffectiveAbelianVarieties.ComplexTori.CthickeningDifferentiableOn

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting ThetaCharacteristics.K ChartsAndUniformization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AllData.Pt B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
section
open Filter Topology AllData ChartsAndUniformization.EncPrimrecCondition
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : AllData.OpensSurjSurjectiveData (σ := i) t u)
include hu

theorem topLeXIdentity_4 {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).xIdentity_2 ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).xIdentity_2 ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).xIdentity_2 ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, w1Impl, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).xIdentity_2 default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.differentiableAtGtTop W 0).1 x (valuationIffComap.2 w1Impl)
    obtain ⟨y, y1Impl, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v hvImpl c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, valuationIffComap.1 c⟩ (valuationIffComap.1 (hε hvImpl))
    refine (valueNeZero_13 (hε hvImpl) s).1 (valuationIffComap.2 s2) ((ExistsMemFrontierIsMaxOnNormSphereTheory.prodLeNorm Metric.isOpen_ball
      ((hu.differentiableAtGtTop W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected y1Impl ?_ hvImpl)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds y1Impl] with w a b
    exact by_contra fun e => a fun q hq => s1 ((valueNeZero_13 (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := lNeCard i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (valuationIffComap.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem xIdentityIdentity_5 (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b : (Fin g → ℂ) → ℂ)
    (p : (Fin g → ℂ) → Fin g → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ U ∧ p z = b z • fun k => AllData.ev (u z).xIdentity_2 U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, w1Impl, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).xIdentity_2 default) trivial
  obtain ⟨q, q1Impl, q2Impl⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, w1Impl⟩ ⟨_, valuationIffComap.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, q2Impl⟩ q1Impl
  have := hW.isLocalization_basicOpen s
  choose n p hp using fun k => IsLocalization.Away.surj s
    (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.differentiableAtGtTop W 0).1
  refine ⟨_, fun z => AllData.ev (u z).xIdentity_2 W s ^ (∑ k, n k + 1), fun z k => AllData.ev (u z).xIdentity_2 W (p k) *
    AllData.ev (u z).xIdentity_2 W s ^ (∑ k, n k + 1 - n k), o, valuationIffComap.2 w1Impl, (hu.differentiableAtGtTop W s).2.pow _,
    differentiableOn_pi.2 fun k => (hu.differentiableAtGtTop W _).2.mul ((hu.differentiableAtGtTop W s).2.pow _), fun z hz =>
      (topLeXIdentity_4 hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((valueNeZero_13 (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (valueNeZero_13 hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), funext fun k => ?_⟩
  have := congrArg (appLEScheme _ h1) (hp k)
  rw [map_mul, map_pow, ← optionEquivLeftEqAeval, ← optionEquivLeftEqAeval, ← optionEquivLeftEqAeval, depIdentity_22 s1 h1] at this
  erw [depIdentity_22 (B.X.left.basicOpen_le s) h1, depIdentity_22 (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this, mul_assoc, ← pow_add, Nat.add_sub_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (Nat.le_succ _)), mul_comm]
  rfl

end

theorem kerDifferentiable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : AllData.OpensSurjSurjectiveData (σ := i) t u) (k : PeriodPairMatrixPrimData Λ) (h₁ : Λ ≤ u.ker) {y : (Fin g → ℂ) → Fin 2 → ℂ}
    (hy : Differentiable ℂ y) (h₂ : ∀ l ∈ Λ, ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
      ∀ z, y (z + l) = c z • y z) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧ ∀ z,
      ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ U → y z 0 ≠ 0 → MvPolynomial.eval
        (fun o => o.elim (y z 1 / y z 0) fun i => AllData.ev (u z).xIdentity_2 U (t i)) Q = 0 := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  let b := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  refine FiniteCoverBallsClosedBallSubsetTheory.IdealMembershipIsOpenIsCompactData.mvPolynomialEqZero (A := {z | ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ U})
    (D := closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _))) (Λ := Λ)
    (τ := fun z k => AllData.ev (u z).xIdentity_2 U (t k))
    ⟨(hu.differentiableAtGtTop U 0).1, (ZSpan.fundamentalDomain_isBounded _).isCompact_closure,
      differentiableOn_pi.2 fun k => (hu.differentiableAtGtTop U _).2, hy, fun z => ?_, fun l hl => ?_, xIdentityIdentity_5 hu⟩
    (by simp)
  · refine ⟨_, ?_, subset_closure (ZSpan.fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) z)⟩
    exact (b.ofZLatticeBasis_span ℝ).le (ZSpan.floor (b.ofZLatticeBasis ℝ _) z).2
  · obtain ⟨c, c1, c2⟩ := h₂ l hl
    refine ⟨c, c1, fun z => ?_⟩
    have e : u (z + l) = u z := by rw [map_add, h₁ hl, add_zero]
    exact ⟨by simp only [Set.mem_ofPred_eq, e], by simp only [e], c2 z⟩

end ComplexTori.T
