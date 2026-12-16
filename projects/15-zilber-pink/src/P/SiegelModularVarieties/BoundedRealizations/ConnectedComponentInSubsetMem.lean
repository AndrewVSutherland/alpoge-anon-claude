import P.SiegelModularVarieties.BoundedRealizations.Hscalar

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

section
variable {g : MatrixMvPolynomialMatrixZeroLocus} {d e : Type}

private def inrIdentity_35 (γ : submoduleAddSubmonoid g) (x : inrIdentitySubmodule g d e) : inrIdentitySubmodule g d e := (x.1, inrIdentity γ x.2)

private lemma inrIdentityEqX (hJImpl : SubmoduleSubalgebraSubringCondition) (x : inrIdentitySubmodule g d e) : inrIdentity_35 1 x = x := by
  simp only [inrIdentity_35, inrIdentity, (hJImpl g x.2.1).1]

private lemma inrIdentityIdentity_3 (hJImpl : SubmoduleSubalgebraSubringCondition) (γ' γ : submoduleAddSubmonoid g) (x : inrIdentitySubmodule g d e)
    (hx : subalgebraSubring γ x.2.1) : inrIdentity_35 (γ' * γ) x = inrIdentity_35 γ' (inrIdentity_35 γ x) := by
  simp only [inrIdentity_35, inrIdentity, ((hJImpl g x.2.1).2 γ hx).2.2.2 γ' |>.2]

variable [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule g d e)} {Γ : Subgroup (submoduleAddSubmonoid g)}

private lemma continuousOnInrIdentity (hJImpl : SubmoduleSubalgebraSubringCondition) (hS : MvPolynomialSubgroupMemZeroLocusData h S Γ) {γ : submoduleAddSubmonoid g} (hγ : γ ∈ Γ) :
    ContinuousOn (inrIdentity_35 γ) S := by
  intro x hx
  have ha : ContinuousAt (submoduleInProof_13 γ) x.2.1 :=
    ((hJImpl g x.2.1).2 γ ((hS.mem x hx).2 γ hγ)).1.continuousAt
  have hc : ContinuousAt (fun y : inrIdentitySubmodule g d e => (y.1, (submoduleInProof_13 γ y.2.1, y.2.2))) x :=
    continuousAt_fst.prodMk ((ha.comp (f := fun y : inrIdentitySubmodule g d e => y.2.1) (by fun_prop)).prodMk
      (by fun_prop))
  exact hc.continuousWithinAt

private lemma inrIdentityMemConnectedComponentIn (hJImpl : SubmoduleSubalgebraSubringCondition) (hS : MvPolynomialSubgroupMemZeroLocusData h S Γ) {p : inrIdentitySubmodule g d e} {γ : submoduleAddSubmonoid g}
    (hγ : γ ∈ Γ) {x : inrIdentitySubmodule g d e} (hx : x ∈ connectedComponentIn S p)
    (hγx : inrIdentity_35 γ x ∈ connectedComponentIn S p) {y : inrIdentitySubmodule g d e}
    (hy : y ∈ connectedComponentIn S p) : inrIdentity_35 γ y ∈ connectedComponentIn S p := by
  have hsub : inrIdentity_35 γ '' connectedComponentIn S p ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.intermediateFieldAlgebraicNumbers γ hγ z (connectedComponentIn_subset S p hz)
  have hpre : IsPreconnected (inrIdentity_35 γ '' connectedComponentIn S p) :=
    isPreconnected_connectedComponentIn.image _
      ((continuousOnInrIdentity hJImpl hS hγ).mono (connectedComponentIn_subset S p))
  have := hpre.subset_connectedComponentIn (Set.mem_image_of_mem _ hx) hsub
  rw [← connectedComponentIn_eq hγx] at this
  exact this (Set.mem_image_of_mem _ hy)

private def adjoinLeSubmodule (hJImpl : SubmoduleSubalgebraSubringCondition) (hS : MvPolynomialSubgroupMemZeroLocusData h S Γ) (p : inrIdentitySubmodule g d e) (hp : p ∈ S) : Subgroup (submoduleAddSubmonoid g) where
  carrier := {γ | γ ∈ Γ ∧ ∀ y ∈ connectedComponentIn S p, inrIdentity_35 γ y ∈ connectedComponentIn S p}
  one_mem' := ⟨Γ.one_mem, fun y hy => by rwa [inrIdentityEqX hJImpl]⟩
  mul_mem' := by
    intro a b hamem hElimMembership
    obtain ⟨ha, arithmeticSubmoduleMatrix_87⟩ := hamem
    obtain ⟨hb, sizesInProof_6⟩ := hElimMembership
    refine ⟨Γ.mul_mem ha hb, fun y hy => ?_⟩
    rw [inrIdentityIdentity_3 hJImpl a b y ((hS.mem y (connectedComponentIn_subset S p hy)).2 b hb)]
    exact arithmeticSubmoduleMatrix_87 _ (sizesInProof_6 y hy)
  inv_mem' := by
    intro a hamem
    obtain ⟨ha, arithmeticSubmoduleMatrix_87⟩ := hamem
    have hPowLeJ_6 := mem_connectedComponentIn hp
    have hback : inrIdentity_35 a⁻¹ (inrIdentity_35 a p) = p := by
      rw [← inrIdentityIdentity_3 hJImpl a⁻¹ a p ((hS.mem p hp).2 a ha), inv_mul_cancel, inrIdentityEqX hJImpl]
    refine ⟨Γ.inv_mem ha, fun y hy => ?_⟩
    exact inrIdentityMemConnectedComponentIn hJImpl hS (Γ.inv_mem ha) (arithmeticSubmoduleMatrix_87 p hPowLeJ_6) (by rw [hback]; exact hPowLeJ_6) hy

private lemma analyticOnNhdGtInrIdentity (hJImpl : SubmoduleSubalgebraSubringCondition) (hS : MvPolynomialSubgroupMemZeroLocusData h S Γ) {γ : submoduleAddSubmonoid g} (hγ : γ ∈ Γ)
    {σ : (d → ℂ) → ZModTailDistSigData g e} {D : Set (d → ℂ)} (hσ : AnalyticOnNhd ℂ σ D)
    (ballInProof_13 : ∀ w ∈ D, (w, σ w) ∈ S) : AnalyticOnNhd ℂ (fun w => inrIdentity γ (σ w)) D := by
  intro w hw
  have hA : AnalyticAt ℂ (submoduleInProof_13 γ) (σ w).1 := ((hJImpl g (σ w).1).2 γ ((hS.mem _ (ballInProof_13 w hw)).2 γ hγ)).1
  show AnalyticAt ℂ (fun w => (submoduleInProof_13 γ (σ w).1, (σ w).2)) w
  have h1 : AnalyticAt ℂ (fun w => (σ w).1) w :=
    AnalyticAt.comp (g := fun q : ZModTailDistSigData g e => q.1) analyticAt_fst (hσ w hw)
  have h2 : AnalyticAt ℂ (fun w => (σ w).2) w :=
    AnalyticAt.comp (g := fun q : ZModTailDistSigData g e => q.2) analyticAt_snd (hσ w hw)
  exact (AnalyticAt.comp (g := submoduleInProof_13 γ) (f := fun w => (σ w).1) (x := w) hA h1).prod h2

private lemma inrIdentityMemConnectedComponentIn_2 (hJImpl : SubmoduleSubalgebraSubringCondition) (hS : MvPolynomialSubgroupMemZeroLocusData h S Γ) {p : inrIdentitySubmodule g d e} {γ : submoduleAddSubmonoid g}
    (hγ : γ ∈ Γ) {σ : (d → ℂ) → ZModTailDistSigData g e} {finsuppStrictBound : d → ℂ} {r : ℝ}
    (hσ : AnalyticOnNhd ℂ σ (ball finsuppStrictBound r)) (ballInProof_13 : ∀ w ∈ ball finsuppStrictBound r, (w, σ w) ∈ S)
    {w1Impl : d → ℂ} (hw1 : w1Impl ∈ ball finsuppStrictBound r) (h1 : (w1Impl, inrIdentity γ (σ w1Impl)) ∈ connectedComponentIn S p) :
    ∀ w ∈ ball finsuppStrictBound r, (w, inrIdentity γ (σ w)) ∈ connectedComponentIn S p := by
  have hcont : ContinuousOn (fun w => inrIdentity_35 γ (w, σ w)) (ball finsuppStrictBound r) :=
    (continuousOnInrIdentity hJImpl hS hγ).comp (continuousOn_id.prodMk hσ.continuousOn) ballInProof_13
  have hsub : (fun w => inrIdentity_35 γ (w, σ w)) '' ball finsuppStrictBound r ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS.intermediateFieldAlgebraicNumbers γ hγ _ (ballInProof_13 w hw)
  have := ((convex_ball finsuppStrictBound r).isPreconnected.image _ hcont).subset_connectedComponentIn
    (Set.mem_image_of_mem _ hw1) hsub
  have h1Impl : inrIdentity_35 γ (w1Impl, σ w1Impl) ∈ connectedComponentIn S p := h1
  rw [← connectedComponentIn_eq h1Impl] at this
  exact fun w hw => this (Set.mem_image_of_mem _ hw)

end

theorem connectedComponentInSubsetMem : MvPolynomialSubgroupCondition_7 := by
  intro hJImpl g d e _ _ h S Γ hS p hp
  classical
  refine ⟨adjoinLeSubmodule hJImpl hS p hp, fun γ hγ => hγ.1, ?_⟩
  have hCS := connectedComponentIn_subset S p
  refine ⟨hS.ne, fun x hx => ⟨(hS.mem x (hCS hx)).1, fun γ hγ => (hS.mem x (hCS hx)).2 γ hγ.1⟩,
    fun γ hγ x hx => hγ.2 x hx, ?_, fun x hx => ?_⟩
  · intro finsuppStrictBound hw0
    obtain ⟨r, hr, 𝓑, hfin, hsecImpl, hcov⟩ := hS.loc finsuppStrictBound hw0
    let good : ((d → ℂ) → ZModTailDistSigData g e) → Prop := fun σ =>
      ∃ γ ∈ Γ, ∃ w ∈ ball finsuppStrictBound r, (w, inrIdentity γ (σ w)) ∈ connectedComponentIn S p
    let pick : ((d → ℂ) → ZModTailDistSigData g e) → submoduleAddSubmonoid g := fun σ => if hg : good σ then hg.choose else 1
    have hMonomialIdentity : ∀ σ, good σ → pick σ ∈ Γ ∧
        ∃ w ∈ ball finsuppStrictBound r, (w, inrIdentity (pick σ) (σ w)) ∈ connectedComponentIn S p := by
      intro σ hg
      have hpe : pick σ = hg.choose := dite_eq_left_of_eq_true (eq_true hg)
      rw [hpe]
      exact hg.choose_spec
    refine ⟨r, hr, (fun σ w => inrIdentity (pick σ) (σ w)) '' {σ | σ ∈ 𝓑 ∧ good σ},
      (hfin.subset fun σ hσ => hσ.1).image _, ?_, ?_⟩
    · rintro _ ⟨σ, ⟨hBall_16, hg⟩, rfl⟩
      obtain ⟨hγ, w1Impl, hw1, h1⟩ := hMonomialIdentity σ hg
      exact ⟨analyticOnNhdGtInrIdentity hJImpl hS hγ (hsecImpl σ hBall_16).1 (hsecImpl σ hBall_16).2,
        inrIdentityMemConnectedComponentIn_2 hJImpl hS hγ (hsecImpl σ hBall_16).1 (hsecImpl σ hBall_16).2 hw1 h1⟩
    · intro q hq hq1Impl
      obtain ⟨γ, hγ, σ, hBall_16, hConnectedComponentIn_5⟩ := hcov q (hCS hq) hq1Impl
      have hg : good σ := ⟨γ, hγ, q.1, hq1Impl, by rw [← hConnectedComponentIn_5]; exact hq⟩
      obtain ⟨hSubMemIdeal_2, w1Impl, hw1, h1⟩ := hMonomialIdentity σ hg
      have hBallContinuousOn := inrIdentityMemConnectedComponentIn_2 hJImpl hS hSubMemIdeal_2 (hsecImpl σ hBall_16).1 (hsecImpl σ hBall_16).2 hw1 h1
      have hden : subalgebraSubring (pick σ) (σ q.1).1 :=
        (hS.mem _ ((hsecImpl σ hBall_16).2 q.1 hq1Impl)).2 _ hSubMemIdeal_2
      have homogeneousComponentMemMove : inrIdentity_35 (γ * (pick σ)⁻¹) (q.1, inrIdentity (pick σ) (σ q.1)) = q := by
        have := inrIdentityIdentity_3 hJImpl (γ * (pick σ)⁻¹) (pick σ) (q.1, σ q.1) hden
        rw [inv_mul_cancel_right] at this
        show inrIdentity_35 _ (inrIdentity_35 (pick σ) (q.1, σ q.1)) = q
        rw [← this]
        exact Prod.ext rfl hConnectedComponentIn_5.symm
      have hδ : γ * (pick σ)⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem hSubMemIdeal_2)
      refine ⟨γ * (pick σ)⁻¹, ⟨hδ, fun y hy => inrIdentityMemConnectedComponentIn hJImpl hS hδ (hBallContinuousOn q.1 hq1Impl)
        (by rw [homogeneousComponentMemMove]; exact hq) hy⟩, _, ⟨σ, ⟨hBall_16, hg⟩, rfl⟩, (congrArg Prod.snd homogeneousComponentMemMove).symm⟩
  · obtain ⟨W, hW, hinj⟩ := hS.inj x (hCS hx)
    exact ⟨W, hW, hinj.mono (Set.inter_subset_inter_left _ hCS)⟩

end PureShimura.MonodromyFramework
