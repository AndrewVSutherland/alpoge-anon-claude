import Mathlib
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition

set_option autoImplicit false

namespace PureShimura.AlgebraicCoordinates

theorem multisetLeProd_5 (η : ℝ) (hη : 0 ≤ η) : ∀ (m : Multiset ℝ), (∀ x ∈ m, η ≤ x) →
    η ^ Multiset.card m ≤ m.prod := by
  intro m
  induction m using Multiset.induction_on with
  | empty => intro _; simp
  | cons x m ih =>
    intro h
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    have hx : η ≤ x := h x (Multiset.mem_cons_self x m)
    exact mul_le_mul hx (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))
      (pow_nonneg hη _) (le_trans hη hx)

theorem isRootStrictBound_2 (p : Polynomial ℂ) (hp : p.Monic) (τ₀ : ℂ) (η : ℝ) (hη : 0 < η)
    (finsuppSingle_53 : ‖p.eval τ₀‖ < η ^ p.natDegree) : ∃ r, p.IsRoot r ∧ ‖r - τ₀‖ < η := by
  by_contra hcon
  push_neg at hcon
  have hsplit : (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree
  have heval : p.eval τ₀ = (p.roots.map fun a => τ₀ - a).prod := by
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hnorm : ‖p.eval τ₀‖ = ((p.roots.map fun a => τ₀ - a).map fun x => ‖x‖).prod := by
    rw [heval]
    have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map fun a => τ₀ - a)
    simpa using this
  have hlowImpl := multisetLeProd_5 η hη.le ((p.roots.map fun a => τ₀ - a).map fun x => ‖x‖) (by
    intro x hx
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hr : p.IsRoot a := (Polynomial.mem_roots hp.ne_zero).1 ha
    rw [norm_sub_rev]
    exact hcon a hr)
  rw [Multiset.card_map, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, ← hnorm] at hlowImpl
  linarith

theorem normLeRange_11 (p : Polynomial ℂ) (hp : p.Monic) (r : ℂ) (hr : p.IsRoot r) :
    ‖r‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hp.ne_zero hr
  have h2 : Polynomial.cauchyBound p ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ := by
    unfold Polynomial.cauchyBound
    rw [hp.leadingCoeff, nnnorm_one, div_one, add_comm]
    gcongr
    exact Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊)
      (fun _ _ => by positivity) hi
  have h3 : ((Polynomial.cauchyBound p : NNReal) : ℝ) ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
    have := NNReal.coe_le_coe.2 h2
    simpa using this
  exact le_trans h1.le h3

theorem distNeZero_2 {σ : Type} [Fintype σ] (a : MvPolynomial σ ℂ) (ha : a ≠ 0) (y₀ : σ → ℂ)
    (r : ℝ) (hr : 0 < r) : ∃ y, dist y y₀ < r ∧ MvPolynomial.eval y a ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply ha
  refine MvPolynomial.funext_set (fun i => Metric.ball (y₀ i) r)
    (fun i => infinite_of_mem_nhds (y₀ i) (Metric.ball_mem_nhds _ hr)) ?_
  intro x hx
  rw [map_zero]
  apply hcon
  rw [dist_pi_lt_iff hr]
  intro i; exact hx i (Set.mem_univ i)

set_option synthInstance.maxHeartbeats 400000 in
theorem mvPolynomialSubsetClosure (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (hP : P.IsPrime)
    (h : MvPolynomial κ ℂ) (hh : h ∉ P) :
    MvPolynomial.zeroLocus ℂ P ⊆
      closure {x ∈ MvPolynomial.zeroLocus ℂ P | MvPolynomial.eval x h ≠ 0} := by
  classical
  haveI : P.IsPrime := hP
  haveI : Algebra.FiniteType ℂ (MvPolynomial κ ℂ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P)
      (Ideal.Quotient.mkₐ_surjective ℂ P)
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial κ ℂ ⧸ P)
  set V := MvPolynomial.zeroLocus ℂ P with hVdef
  letI : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P) := g.toRingHom.toAlgebra
  have hint : ∀ u : MvPolynomial κ ℂ ⧸ P, IsIntegral (MvPolynomial (Fin s) ℂ) u := fun u => hgint u
  haveI : Module.IsTorsionFree (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hginj
  choose L hL using fun i : Fin s => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  set π : (κ → ℂ) → (Fin s → ℂ) := fun z i => MvPolynomial.eval z (L i) with mvPolynomialSubalgebraOpens
  have hContinuousEqContinuousOnUniv : Continuous π := continuous_pi fun i => MvPolynomial.continuous_eval (L i)
  let ev : ∀ z, z ∈ V → ((MvPolynomial κ ℂ ⧸ P) →ₐ[ℂ] ℂ) := fun z hz =>
    Ideal.Quotient.liftₐ P (MvPolynomial.aeval z) (fun f hf => hz f hf)
  have hIdealEqMvPolynomial_4 : ∀ z (hz : z ∈ V) f, ev z hz (Ideal.Quotient.mk P f) = MvPolynomial.eval z f := by
    intro z hz f
    simp [ev, Ideal.Quotient.liftₐ_apply, MvPolynomial.coe_aeval_eq_eval]
  have hMvPolynomialIdentity_85 : ∀ z (hz : z ∈ V) b, ev z hz (g b) = MvPolynomial.eval (π z) b := by
    intro z hz b
    have h1 : (ev z hz).comp g = MvPolynomial.aeval (π z) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, ← hL i, hIdealEqMvPolynomial_4, MvPolynomial.aeval_X]
    have h2 := congrArg (fun φ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ => φ b) h1
    simpa [MvPolynomial.coe_aeval_eq_eval] using h2
  have hPolynomialMembership_3 : ∀ z (hz : z ∈ V) (G : Polynomial (MvPolynomial (Fin s) ℂ))
      (u : MvPolynomial κ ℂ ⧸ P),
      ev z hz (Polynomial.aeval u G) = (G.map (MvPolynomial.eval (π z))).eval (ev z hz u) := by
    intro z hz G u
    rw [Polynomial.aeval_def, Polynomial.eval_map]
    have h1 := Polynomial.hom_eval₂ G (algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P))
      ((ev z hz : (MvPolynomial κ ℂ ⧸ P) →ₐ[ℂ] ℂ) : (MvPolynomial κ ℂ ⧸ P) →+* ℂ) u
    have h2 : ((ev z hz : (MvPolynomial κ ℂ ⧸ P) →ₐ[ℂ] ℂ) : (MvPolynomial κ ℂ ⧸ P) →+* ℂ).comp
        (algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P)) = MvPolynomial.eval (π z) :=
      RingHom.ext fun b => hMvPolynomialIdentity_85 z hz b
    rw [h2] at h1
    exact h1
  have hEqInProof_34 : (Ideal.Quotient.mk P h) ≠ 0 := fun h0 => hh (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨Qh, hMinpolyMvPolynomial⟩ : ∃ Q, Q = minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P h) := ⟨_, rfl⟩
  have hMonicEqMinpoly : Qh.Monic := hMinpolyMvPolynomial ▸ minpoly.monic (hint _)
  have hPolynomialEqMinpoly_2 : Polynomial.aeval (Ideal.Quotient.mk P h) Qh = 0 := hMinpolyMvPolynomial ▸ minpoly.aeval _ _
  have ha : Qh.coeff 0 ≠ 0 := by
    intro hc
    obtain ⟨Q', hQ'⟩ := Polynomial.X_dvd_iff.2 hc
    have hMvPolynomialIdentity_31 : Q'.Monic := by
      have h1 := hMonicEqMinpoly
      rw [hQ'] at h1
      exact Polynomial.Monic.of_mul_monic_left Polynomial.monic_X h1
    have hPolynomialIdentity_5 : Polynomial.aeval (Ideal.Quotient.mk P h) Q' = 0 := by
      have h1 := hPolynomialEqMinpoly_2
      rw [hQ', map_mul, Polynomial.aeval_X] at h1
      exact (mul_eq_zero.1 h1).resolve_left hEqInProof_34
    have hdegImpl : Qh.degree ≤ Q'.degree := hMinpolyMvPolynomial ▸ minpoly.min _ _ hMvPolynomialIdentity_31 hPolynomialIdentity_5
    rw [hQ', Polynomial.degree_mul, Polynomial.degree_X,
      Polynomial.degree_eq_natDegree hMvPolynomialIdentity_31.ne_zero] at hdegImpl
    norm_cast at hdegImpl
    omega
  have botInProof_2 : ∀ z (hz : z ∈ V), MvPolynomial.eval (π z) (Qh.coeff 0) ≠ 0 →
      MvPolynomial.eval z h ≠ 0 := by
    intro z hz hNeInProof h0
    apply hNeInProof
    have h1 := hPolynomialMembership_3 z hz Qh (Ideal.Quotient.mk P h)
    rw [hPolynomialEqMinpoly_2, map_zero, hIdealEqMvPolynomial_4, h0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
    exact h1.symm
  have hQj : ∀ j : κ, ∀ z (hz : z ∈ V),
      ((minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P (MvPolynomial.X j))).map
        (MvPolynomial.eval (π z))).IsRoot (z j) := by
    intro j z hz
    have h1 := hPolynomialMembership_3 z hz (minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P (MvPolynomial.X j)))
      (Ideal.Quotient.mk P (MvPolynomial.X j))
    rw [minpoly.aeval, map_zero, hIdealEqMvPolynomial_4, MvPolynomial.eval_X] at h1
    exact h1.symm
  have hVcl : IsClosed V := by
    have h1 : V = ⋂ p ∈ P, {x : κ → ℂ | MvPolynomial.eval x p = 0} := by
      ext x; simp [hVdef, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.coe_aeval_eq_eval]
    rw [h1]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hCompInProof_9 : {z | z ∈ V ∧ π z = π x}.Finite := by
    refine Set.Finite.subset (Set.Finite.pi (t := fun j => {r | ((minpoly (MvPolynomial (Fin s) ℂ)
      (Ideal.Quotient.mk P (MvPolynomial.X j))).map (MvPolynomial.eval (π x))).IsRoot r})
      fun j => Polynomial.finite_setOf_isRoot ((minpoly.monic (hint _)).map _).ne_zero) ?_
    rintro z ⟨hz, quotientInProof_4⟩ j _
    have h1 := hQj j z hz
    rw [quotientInProof_4] at h1
    exact h1
  have hjj : ∀ p : κ → ℂ, p ≠ x → ∃ j, p j ≠ x j := fun p hp => Function.ne_iff.1 hp
  choose jjImpl hjj' using hjj
  obtain ⟨f, hfdefImpl⟩ : ∃ f : MvPolynomial κ ℂ, f = ∏ p ∈ hCompInProof_9.toFinset, (if hp : p = x then 1 else
      (MvPolynomial.X (jjImpl p hp) - MvPolynomial.C (p (jjImpl p hp)))) := ⟨_, rfl⟩
  have hMvPolynomialEqToFinset : ∀ z, MvPolynomial.eval z f = ∏ p ∈ hCompInProof_9.toFinset, (if hp : p = x then 1 else
      (z (jjImpl p hp) - p (jjImpl p hp))) := by
    intro z
    rw [hfdefImpl, map_prod]
    apply Finset.prod_congr rfl
    intro p _
    split_ifs <;> simp
  have hfx : MvPolynomial.eval x f ≠ 0 := by
    rw [hMvPolynomialEqToFinset, Finset.prod_ne_zero_iff]
    intro p _
    split_ifs with hp
    · exact one_ne_zero
    · exact sub_ne_zero.2 (hjj' p hp).symm
  have hsep : ∀ z ∈ V, π z = π x → MvPolynomial.eval z f = MvPolynomial.eval x f → z = x := by
    intro z hz quotientInProof_4 hzf
    by_contra hzx
    apply hfx
    rw [← hzf, hMvPolynomialEqToFinset]
    apply Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset hCompInProof_9).2 ⟨hz, quotientInProof_4⟩)
    rw [dif_neg hzx, sub_self]
  obtain ⟨F, hArgIdentity⟩ : ∃ F, F = minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P f) := ⟨_, rfl⟩
  have monicInProof_34 : F.Monic := hArgIdentity ▸ minpoly.monic (hint _)
  have hFa : Polynomial.aeval (Ideal.Quotient.mk P f) F = 0 := hArgIdentity ▸ minpoly.aeval _ _
  have hPolynomialAeval_2 : ∀ G, Polynomial.aeval (Ideal.Quotient.mk P f) G = 0 → F ∣ G := fun G hG =>
    hArgIdentity ▸ minpoly.isIntegrallyClosed_dvd (hint _) hG
  have hFMemDep : ∀ z (hz : z ∈ V),
      (F.map (MvPolynomial.eval (π z))).eval (MvPolynomial.eval z f) = 0 := by
    intro z hz
    have h1 := hPolynomialMembership_3 z hz F (Ideal.Quotient.mk P f)
    rw [hFa, map_zero, hIdealEqMvPolynomial_4] at h1
    exact h1.symm
  obtain ⟨Φ, coeffInProof_58, hzb⟩ : ∃ Φ : (Fin s → ℂ) → ℝ, Continuous Φ ∧ ∀ z ∈ V, ∀ j, ‖z j‖ ≤ Φ (π z) := by
    refine ⟨fun y => ∑ j : κ, (1 + ∑ i ∈ Finset.range (minpoly (MvPolynomial (Fin s) ℂ)
      (Ideal.Quotient.mk P (MvPolynomial.X j))).natDegree, ‖MvPolynomial.eval y ((minpoly
      (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P (MvPolynomial.X j))).coeff i)‖),
      continuous_finset_sum _ fun j _ => continuous_const.add
        (continuous_finset_sum _ fun i _ => (MvPolynomial.continuous_eval _).norm), ?_⟩
    intro z hz j
    have hm := (minpoly.monic (hint (Ideal.Quotient.mk P (MvPolynomial.X j)))).map
      (MvPolynomial.eval (π z))
    have h1 := normLeRange_11 _ hm (z j) (hQj j z hz)
    rw [(minpoly.monic (hint _)).natDegree_map] at h1
    simp only [Polynomial.coeff_map] at h1
    refine le_trans h1 ?_
    beta_reduce
    exact Finset.single_le_sum (f := fun j => 1 + ∑ i ∈ Finset.range (minpoly (MvPolynomial (Fin s) ℂ)
      (Ideal.Quotient.mk P (MvPolynomial.X j))).natDegree, ‖MvPolynomial.eval (π z) ((minpoly
      (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P (MvPolynomial.X j))).coeff i)‖)
      (fun j' _ => by positivity) (Finset.mem_univ j)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (π x) 1).exists_bound_of_continuousOn coeffInProof_58.continuousOn
  have hScl : IsClosed {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} :=
    hVcl.inter ((isClosed_le (hContinuousEqContinuousOnUniv.dist continuous_const) continuous_const).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have hSb : {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} ⊆ Metric.closedBall 0 (max M 0) := by
    rintro z ⟨hz, distMvPolynomial, -⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun j => ?_
    exact le_trans (hzb z hz j) (le_trans (Real.le_norm_self _)
      ((hM _ (Metric.mem_closedBall.2 distMvPolynomial)).trans (le_max_left _ _)))
  have hSc : IsCompact {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} :=
    Metric.isCompact_of_isClosed_isBounded hScl (Metric.isBounded_closedBall.subset hSb)
  have finsuppSingle_55 : Continuous fun z => dist (π z) (π x) + dist (MvPolynomial.eval z f) (MvPolynomial.eval x f) :=
    (hContinuousEqContinuousOnUniv.dist continuous_const).add ((MvPolynomial.continuous_eval f).dist continuous_const)
  obtain ⟨δ, hδ, hSBound_5⟩ : ∃ δ > 0, ∀ z ∈ {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x},
      δ ≤ dist (π z) (π x) + dist (MvPolynomial.eval z f) (MvPolynomial.eval x f) := by
    rcases Set.eq_empty_or_nonempty {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} with hemp | hNeInProof
    · exact ⟨1, one_pos, fun z hz => by rw [hemp] at hz; simp at hz⟩
    · obtain ⟨z₀, hz₀, hminImpl⟩ := hSc.exists_isMinOn hNeInProof finsuppSingle_55.continuousOn
      refine ⟨_, ?_, fun z hz => isMinOn_iff.1 hminImpl z hz⟩
      obtain ⟨hBtInProof, -, hAndEventuallyBallMemNhds⟩ := hz₀
      by_contra hle
      push_neg at hle
      have e1 := dist_nonneg (x := π z₀) (y := π x)
      have e2 := dist_nonneg (x := MvPolynomial.eval z₀ f) (y := MvPolynomial.eval x f)
      have h1 : dist (π z₀) (π x) = 0 := le_antisymm (by linarith) e1
      have h2 : dist (MvPolynomial.eval z₀ f) (MvPolynomial.eval x f) = 0 :=
        le_antisymm (by linarith) e2
      have h3 := hsep z₀ hBtInProof (dist_eq_zero.1 h1) (dist_eq_zero.1 h2)
      rw [h3, dist_self] at hAndEventuallyBallMemNhds
      linarith

  have hF0 : (F.map (MvPolynomial.eval (π x))).eval (MvPolynomial.eval x f) = 0 := hFMemDep x hx
  have hContinuous_3 : Continuous fun y : Fin s → ℂ =>
      (F.map (MvPolynomial.eval y)).eval (MvPolynomial.eval x f) := by
    have h1 : (fun y : Fin s → ℂ => (F.map (MvPolynomial.eval y)).eval (MvPolynomial.eval x f)) =
        fun y => ∑ i ∈ Finset.range (F.natDegree + 1),
          MvPolynomial.eval y (F.coeff i) * (MvPolynomial.eval x f) ^ i := by
      funext y
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    rw [h1]
    exact continuous_finset_sum _ fun i _ => (MvPolynomial.continuous_eval _).mul continuous_const
  have hValuePos_37 : 0 < (δ / 2) ^ F.natDegree := pow_pos (half_pos hδ) _
  obtain ⟨ρ, hρ, toWInProof⟩ := Metric.continuousAt_iff.1 (hContinuous_3.continuousAt (x := π x)) _ hValuePos_37
  obtain ⟨y, distInProof_13, hya⟩ := distNeZero_2 (Qh.coeff 0) ha (π x) (min ρ (min 1 (δ / 2)))
    (lt_min hρ (lt_min one_pos (half_pos hδ)))
  have hSubmoduleEqBy : dist y (π x) < ρ := lt_of_lt_of_le distInProof_13 (min_le_left _ _)
  have hy1 : dist y (π x) < 1 := lt_of_lt_of_le distInProof_13 ((min_le_right _ _).trans (min_le_left _ _))
  have hDistEqLtOfLtOfLe : dist y (π x) < δ / 2 := lt_of_lt_of_le distInProof_13 ((min_le_right _ _).trans (min_le_right _ _))
  have finsuppSingle_53 := toWInProof hSubmoduleEqBy
  rw [hF0, dist_zero_right] at finsuppSingle_53
  obtain ⟨τ, hτ, hMvPolynomialEval_5⟩ := isRootStrictBound_2 (F.map (MvPolynomial.eval y)) (monicInProof_34.map _)
    (MvPolynomial.eval x f) (δ / 2) (half_pos hδ) (by rwa [monicInProof_34.natDegree_map])
  obtain ⟨z, hzV, quotientInProof_4, hzf⟩ : ∃ z ∈ V, π z = y ∧ MvPolynomial.eval z f = τ := by
    letI : Algebra (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P) :=
      (Polynomial.aeval (Ideal.Quotient.mk P f)).toRingHom.toAlgebra
    have hA : ∀ G, algebraMap (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P) G =
        Polynomial.aeval (Ideal.Quotient.mk P f) G := fun G => rfl
    haveI : Algebra.IsIntegral (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P) :=
      ⟨fun u => by
        obtain ⟨p, hpmImpl, hp⟩ := hint u
        refine ⟨p.map Polynomial.C, hpmImpl.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have h1 : (algebraMap (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P)).comp
            Polynomial.C = algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ P) :=
          RingHom.ext fun b => by rw [RingHom.comp_apply, hA, Polynomial.aeval_C]
        rw [h1]; exact hp⟩
    obtain ⟨m, hm⟩ : ∃ m : Ideal (Polynomial (MvPolynomial (Fin s) ℂ)),
        m = RingHom.ker (Polynomial.eval₂RingHom (MvPolynomial.eval y) τ) := ⟨_, rfl⟩
    haveI : m.IsPrime := hm ▸ RingHom.ker_isPrime _
    have hmem : ∀ G : Polynomial (MvPolynomial (Fin s) ℂ),
        G ∈ m ↔ (G.map (MvPolynomial.eval y)).eval τ = 0 := by
      intro G
      rw [hm, RingHom.mem_ker, Polynomial.coe_eval₂RingHom, Polynomial.eval_map]
    have hle : (⊥ : Ideal (MvPolynomial κ ℂ ⧸ P)).under (Polynomial (MvPolynomial (Fin s) ℂ)) ≤ m := by
      intro G hG
      have hG0Impl : Polynomial.aeval (Ideal.Quotient.mk P f) G = 0 := by
        have h1 : algebraMap (Polynomial (MvPolynomial (Fin s) ℂ)) (MvPolynomial κ ℂ ⧸ P) G ∈
            (⊥ : Ideal (MvPolynomial κ ℂ ⧸ P)) := hG
        rw [Ideal.mem_bot] at h1; exact h1
      obtain ⟨c, hc⟩ := hPolynomialAeval_2 G hG0Impl
      rw [hc]
      exact Ideal.mul_mem_right _ _ ((hmem _).2 hτ)
    obtain ⟨Q, -, hQp, isMaximalInProof_12⟩ := Ideal.exists_ideal_over_prime_of_isIntegral m ⊥ hle
    have hQ' : Q.comap (Ideal.Quotient.mk P) ≠ ⊤ := by
      intro htop
      apply hQp.ne_top
      rw [Ideal.eq_top_iff_one] at htop ⊢
      rw [Ideal.mem_comap, map_one] at htop
      exact htop
    obtain ⟨M, hIdealComap, hQdisj⟩ := Ideal.exists_le_maximal _ hQ'
    obtain ⟨z, hzMImpl⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).1 hIdealComap
    have hMvPolynomialIdentity_132 : ∀ w ∈ Q.comap (Ideal.Quotient.mk P), MvPolynomial.eval z w = 0 := by
      intro w hw
      have h1 := hQdisj hw
      rw [hzMImpl, MvPolynomial.mem_vanishingIdeal_singleton_iff] at h1
      simpa [MvPolynomial.coe_aeval_eq_eval] using h1
    have hzV : z ∈ V := by
      intro p hp
      have h1 : p ∈ Q.comap (Ideal.Quotient.mk P) := by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hp]; exact Q.zero_mem
      simpa [MvPolynomial.coe_aeval_eq_eval] using hMvPolynomialIdentity_132 p h1
    have hAlgebraicNumbersDistinct : ∀ u ∈ Q, ev z hzV u = 0 := by
      intro u hu
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective u
      rw [hIdealEqMvPolynomial_4]; exact hMvPolynomialIdentity_132 w (by rw [Ideal.mem_comap]; exact hu)
    have hMLeIntermediateField : ∀ G ∈ m, Polynomial.aeval (Ideal.Quotient.mk P f) G ∈ Q := fun G hG => by
      rw [← isMaximalInProof_12] at hG; exact hG
    refine ⟨z, hzV, ?_, ?_⟩
    · funext i
      have hG : (Polynomial.C (MvPolynomial.X i - MvPolynomial.C (y i)) :
          Polynomial (MvPolynomial (Fin s) ℂ)) ∈ m := by
        rw [hmem]; simp
      have h1 := hAlgebraicNumbersDistinct _ (hMLeIntermediateField _ hG)
      rw [hPolynomialMembership_3] at h1
      simp only [map_sub, Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C,
        MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
      exact sub_eq_zero.1 h1
    · have hG : (Polynomial.X - Polynomial.C (MvPolynomial.C τ) :
          Polynomial (MvPolynomial (Fin s) ℂ)) ∈ m := by
        rw [hmem]; simp
      have h1 := hAlgebraicNumbersDistinct _ (hMLeIntermediateField _ hG)
      rw [hPolynomialMembership_3] at h1
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, MvPolynomial.eval_C] at h1
      rw [hIdealEqMvPolynomial_4] at h1
      exact sub_eq_zero.1 h1
  have hCoeffMemS : z ∉ {z | z ∈ V ∧ dist (π z) (π x) ≤ 1 ∧ ε ≤ dist z x} := by
    intro hCoeffMemS
    have h1 := hSBound_5 z hCoeffMemS
    rw [quotientInProof_4, hzf] at h1
    have h2 : dist τ (MvPolynomial.eval x f) < δ / 2 := by rw [dist_eq_norm]; exact hMvPolynomialEval_5
    linarith
  have hDistEqBy_8 : dist z x < ε := by
    by_contra hc
    push_neg at hc
    exact hCoeffMemS ⟨hzV, by rw [quotientInProof_4]; exact hy1.le, hc⟩
  exact ⟨z, ⟨hzV, botInProof_2 z hzV (by rw [quotientInProof_4]; exact hya)⟩, by rw [dist_comm]; exact hDistEqBy_8⟩

theorem quotientInProof_2 : IdealMvPolynomialCondition_14 := by
  intro κ _ P hP h hh
  exact mvPolynomialSubsetClosure κ P hP h hh

end PureShimura.AlgebraicCoordinates
