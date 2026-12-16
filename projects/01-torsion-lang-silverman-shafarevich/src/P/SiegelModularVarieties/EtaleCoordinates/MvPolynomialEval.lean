import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

theorem mvPolynomialEval_12 : MvPolynomialSubgroupCondition_27 := by
  intro g d e _ _ h S Γ hS g' X φ c hφ hinv hcov
  classical
  obtain ⟨finsuppStrictBound, hw0⟩ : ∃ finsuppStrictBound : d → ℂ, MvPolynomial.eval finsuppStrictBound h ≠ 0 := by
    by_contra hallImpl
    push Not at hallImpl
    exact hS.ne (MvPolynomial.funext fun x => by simp [hallImpl x])
  obtain ⟨r, hr, 𝓑, hfin, hsecImpl, hcover⟩ := hS.loc finsuppStrictBound hw0
  have hopen : IsOpen {w : d → ℂ | MvPolynomial.eval w h ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  obtain ⟨ε, hε, hMetricIsOpenIff⟩ := Metric.isOpen_iff.1 hopen finsuppStrictBound hw0
  set B : Set (d → ℂ) := ball finsuppStrictBound (min r ε)
  have hbasisInr : B ⊆ ball finsuppStrictBound r := ball_subset_ball (min_le_left _ _)
  have coeffInProof_57 : ∀ w ∈ B, MvPolynomial.eval w h ≠ 0 := fun w hw =>
    hMetricIsOpenIff (ball_subset_ball (min_le_right _ _) hw)
  have isOpenInProof_33 : IsOpen B := isOpen_ball
  have hBDistinct : B.Nonempty := ⟨finsuppStrictBound, mem_ball_self (lt_min hr hε)⟩
  have hcont : ∀ σ ∈ 𝓑, ∀ w ∈ B, ContinuousAt (fun y => φ (X.pr (σ y).1)) w := by
    intro σ hσ w hw
    have hp : (w, σ w) ∈ S := (hsecImpl σ hσ).2 w (hbasisInr hw)
    obtain ⟨hContinuousAt_2, hContinuousAt⟩ := X.analyticAtGtPolynomial _ hp
    have cardInProof_127 : ContinuousAt σ w := ((hsecImpl σ hσ).1 w (hbasisInr hw)).continuousAt
    have h2 : ContinuousAt (fun y => (σ y).1) w := continuous_fst.continuousAt.comp cardInProof_127
    have h1 : ContinuousAt (fun y => X.pr (σ y).1) w :=
      ContinuousAt.comp (f := fun y => (σ y).1) hContinuousAt_2.continuousAt h2
    have hmaps : ∀ᶠ y in 𝓝 w, X.pr (σ y).1 ∈ submoduleInProof_11 g' := by
      filter_upwards [isOpenInProof_33.mem_nhds hw] with y hy
      exact (X.analyticAtGtPolynomial _ ((hsecImpl σ hσ).2 y (hbasisInr hy))).2
    exact (hφ _ hContinuousAt).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmaps⟩)
  let A : ((d → ℂ) → ZModTailDistSigData g e) → Set (d → ℂ) := fun σ => {w | w ∈ B ∧ φ (X.pr (σ w).1) = c}
  have hByIdentity_203 : ∀ w ∈ B, ∃ σ ∈ 𝓑, w ∈ A σ := by
    intro w hw
    obtain ⟨q, hq, hqc⟩ := hcov w (coeffInProof_57 w hw)
    obtain ⟨γ, hγ, σ, hσ, hQEqAeval⟩ := hcover (w, q) hq (hbasisInr hw)
    refine ⟨σ, hσ, hw, ?_⟩
    have hp : (w, σ w) ∈ S := (hsecImpl σ hσ).2 w (hbasisInr hw)
    have hSubmoduleIdentity_129 : X.pr (submoduleInProof_13 γ (σ w).1) = submoduleInProof_13 (X.π ⟨γ, hγ⟩) (X.pr (σ w).1) :=
      X.zMod_5 ⟨γ, hγ⟩ (w, σ w) hp
    have hq1Impl : q.1 = submoduleInProof_13 γ (σ w).1 := by
      change q = inrIdentity γ (σ w) at hQEqAeval
      rw [hQEqAeval]
      rfl
    rw [hq1Impl, hSubmoduleIdentity_129, hinv _ _ (X.analyticAtGtPolynomial _ hp).2] at hqc
    exact hqc
  have : Finite 𝓑 := hfin.to_subtype
  let F : Option 𝓑 → Set (d → ℂ) := fun o => o.elim Bᶜ fun σ => closure (A σ.1)
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | σ)
    · exact isOpenInProof_33.isClosed_compl
    · exact isClosed_closure
  have hFUImpl : ⋃ o, F o = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ B
    · obtain ⟨σ, hσ, hwA⟩ := hByIdentity_203 w hw
      exact Set.mem_iUnion.2 ⟨some ⟨σ, hσ⟩, subset_closure hwA⟩
    · exact Set.mem_iUnion.2 ⟨none, hw⟩
  obtain ⟨x, hxB, hxI⟩ := (dense_iUnion_interior_of_closed hFc hFUImpl).inter_open_nonempty B isOpenInProof_33 hBDistinct
  obtain ⟨o, hxo⟩ := Set.mem_iUnion.1 hxI
  rcases o with _ | ⟨σ, hσ⟩
  · exact absurd hxB (interior_subset hxo)
  · refine ⟨x, σ, (hsecImpl σ hσ).1 x (hbasisInr hxB), ?_⟩
    have hV : interior (closure (A σ)) ∩ B ∈ 𝓝 x :=
      (isOpen_interior.inter isOpenInProof_33).mem_nhds ⟨hxo, hxB⟩
    filter_upwards [hV] with w hw
    refine ⟨(hsecImpl σ hσ).2 w (hbasisInr hw.2), ?_⟩
    have hclImpl := mem_closure_image (hcont σ hσ w hw.2) (interior_subset hw.1)
    have himgImpl : (fun y => φ (X.pr (σ y).1)) '' A σ ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa [closure_singleton] using closure_mono himgImpl hclImpl

end SiegelModularVarieties.SequenceOfBlowupsCondition
