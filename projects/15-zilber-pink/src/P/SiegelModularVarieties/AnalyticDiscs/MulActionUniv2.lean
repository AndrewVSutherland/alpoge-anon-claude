import P.SiegelModularVarieties.AnalyticDiscs.MulActionUniv
import P.SiegelModularVarieties.AnalyticDiscs.IsOpenMemTarget
import P.SiegelModularVarieties.ProductLieSubalgebras.MvPolynomialSubgroupCondition
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)

section
variable (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e] {Γ : Subgroup (submoduleAddSubmonoid G)}
section
variable {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)} (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ)
include withReducibleInProof_5 hc
theorem analyticAtGtInrIdentity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : submoduleAddSubmonoid G} (hγ : γ ∈ Γ) {σ : E → ZModTailDistSigData G e} {x : E}
    {w : d → ℂ} (hσ : AnalyticAt ℂ σ x) (hx : (w, σ x) ∈ S) : AnalyticAt ℂ (fun y => inrIdentity γ (σ y)) x :=
  (((withReducibleInProof_5 G (σ x).1).2 γ ((hc.mem _ hx).2 γ hγ)).1.comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)
theorem inrIdentityIdentity_2 (γ : submoduleAddSubmonoid G) {δ : submoduleAddSubmonoid G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : ZModTailDistSigData G e} (hq : (w, q) ∈ S) :
    inrIdentity (γ * δ) q = inrIdentity γ (inrIdentity δ q) := by
  rw [inrIdentity, inrIdentity, inrIdentity, (((withReducibleInProof_5 G q.1).2 δ ((hc.mem _ hq).2 δ hδ)).2.2.2 γ).2]
omit hc [Fintype e] in
theorem inrIdentityEqQ_5 (q : ZModTailDistSigData G e) : inrIdentity 1 q = q := by rw [inrIdentity, (withReducibleInProof_5 G q.1).1]
theorem inrIdentityEqQ_3 {δ : submoduleAddSubmonoid G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : ZModTailDistSigData G e} (hq : (w, q) ∈ S) : inrIdentity δ⁻¹ (inrIdentity δ q) = q := by
  rw [← inrIdentityIdentity_2 withReducibleInProof_5 hc _ hδ hq, inv_mul_cancel, inrIdentityEqQ_5 withReducibleInProof_5]
theorem analyticOnNhdIdentity_6 {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → ZModTailDistSigData G e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => inrIdentity γ (σ x), fun x hx => analyticAtGtInrIdentity withReducibleInProof_5 hc hγ ((h1 σ hσ).1 x hx) ((h1 σ hσ).2 x hx),
    fun x hx => hc.intermediateFieldAlgebraicNumbers γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem joinedInUniv (analyticOnNhdInProof_2 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5) (uniqInProof_4 : TopologicalSpaceMvPolynomial_2) (uniqInProof_3 : MvPolynomialIsPreconnectedCondition_2) (uniqInProof_2 : TopologicalSpaceMvPolynomial_3) {D : MvPolynomial d ℂ} {b o : d → ℂ}
    (hS : IsPreconnected S) (hD : ∀ o, eval o D ≠ 0 → EvalGtNcardCondition h b o) (ho : eval o D ≠ 0) (q q' : ZModTailDistSigData G e)
    (hq : (b, q) ∈ S) (hq' : (b, q') ∈ S) : JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q') := by
  have comapIffValuation : GaloisOrbitLemmas.submonoidEnd_2 h S := ⟨fun p hp => (hc.mem p hp).1, analyticOnNhdInProof_2 G d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := comapIffValuation.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → ZModTailDistSigData G e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := analyticOnNhdIdentity_6 withReducibleInProof_5 hc (comapIffValuation.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let ValuationTacticClass : inrIdentitySubmodule G d e → ZModTailDistSigData G e → Prop := fun p q1Impl =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (pMemIdeal S b (p'.1 - b) Set.univ) (1, p'.2) (0, q1Impl)
  have A1 : ∀ p ∈ S, ∃ q1Impl, ValuationTacticClass p q1Impl := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨q1Impl, h6Impl⟩ := uniqInProof_2 d _ h S b p.1 r σ comapIffValuation hb hr h1 h2
    refine ⟨q1Impl, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually h6Impl] with p' a1 a2
    rwa [a1] at a2
  have BallEncardCondition : ∀ p ∈ S, ∀ q1Impl q2Impl, ValuationTacticClass p q1Impl → ValuationTacticClass p q2Impl → JoinedIn (pMemIdeal S b o Set.univ) (0, q1Impl) (0, q2Impl) := by
    intro p hp q1Impl q2Impl a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((uniqInProof_3 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact uniqInProof_4 d _ h D S b q1Impl q2Impl comapIffValuation hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have BallSigCondition : ∀ q, (b, q) ∈ S → ValuationTacticClass (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : smulSmulIMulIEq, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ q1Impl q2Impl, ValuationTacticClass p q1Impl → ValuationTacticClass p' q2Impl → JoinedIn (pMemIdeal S b o Set.univ) (0, q1Impl) (0, q2Impl))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 q1Impl q2Impl a1 a2 => ?_) (fun x y _ _ h1 q1Impl q2Impl a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (BallSigCondition q hq) (BallSigCondition q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy q1Impl q2Impl a1 a2
    exact (BallEncardCondition x hx _ _ a1 h0).trans (BallEncardCondition y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem existsBallG (ha2Impl : BallEqvCondition) {f : submoduleInProof_9 G → submoduleInProof_9 G'} {π : Γ →* submoduleAddSubmonoid G'} {R : ℝ} (hf : SubgroupSubmoduleAnalyticOnNhdGData S Γ f π R) {b : d → ℂ}
    (hb : eval b h ≠ 0) (hR : ‖b‖ + 1 ≤ R) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
      ∃ q', (b, q') ∈ S ∧ ∀ γ ∈ Γ, ∀ (G'' : ℕ) (F : submoduleInProof_9 G' → submoduleInProof_9 G''), AnalyticOnNhd ℂ F (submoduleInProof_11 G') →
        Set.MapsTo F (submoduleInProof_11 G') (submoduleInProof_11 G'') → Eqv 3 (sym (F (f (inrIdentity γ q').1))) (sym (F (f (inrIdentity γ q).1))) := by
  obtain ⟨r, hr, H⟩ := analyticOnNhdIdentity_6 withReducibleInProof_5 hc hb
  have m1 := min_le_left r 1
  have prodEqMul := min_le_right r 1
  refine ⟨min r 1 / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, hinImpl, e0⟩ := H _ hq (ball_subset_ball (by linarith) hw)
  have hAlgebraMapNeZero : ∀ t ∈ ball (0 : ℂ) 2, ‖t • (w - b)‖ < min r 1 := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < min r 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hw
    rw [norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (hAlgebraMapNeZero t ht).trans_le m1
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  refine ⟨σ b, hinImpl b (mem_ball_self hr), fun γ hγ G'' F hF hF' => ?_⟩
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => inrIdentity γ (σ (b + t • (w - b)))) (ball 0 2) := fun t ht =>
    analyticAtGtInrIdentity withReducibleInProof_5 hc hγ (h1 t ht) (hinImpl _ (hl t ht))
  have h3 : ∀ t ∈ ball (0 : ℂ) 2, f (inrIdentity γ (σ (b + t • (w - b)))).1 ∈ submoduleInProof_11 G' := fun t ht =>
    hf.mem (b + t • (w - b), inrIdentity γ (σ (b + t • (w - b)))) (hc.intermediateFieldAlgebraicNumbers γ hγ _ (hinImpl _ (hl t ht)))
      ((norm_add_le _ _).trans (by linarith [hAlgebraMapNeZero t ht]))
  have hok : AnalyticOnNhdBallMapsToKroneckerData.subalgebraSubring ⟨0, 2, fun t => F (f (inrIdentity γ (σ (b + t • (w - b)))).1)⟩ :=
    ⟨two_pos, hF.comp (hf.analyticAtGtPolynomial.comp (analyticOnNhdGt_2 h2) (Set.mapsTo_univ _ _)) h3, fun t ht => hF' (h3 t ht)⟩
  have := ha2Impl G'' _ hok 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  have e1 : σ w = q := e0
  rw [← e1]
  norm_num at this
  exact this

theorem existsEvalGtUniv (uniq : MvPolynomialSubgroupCondition_16) (lift : SubringMatrixCondition_3) (b o : d → ℂ) (hP : (evalGt h b o).Finite) (hn : (evalGt h b o).Nonempty) :
    ∃ σ : ℂ × ZModTailDistSigData G e → ℂ → ZModTailDistSigData G e, let P := evalGt h b o
    let r : ℂ × ZModTailDistSigData G e → ℂ × ZModTailDistSigData G e → Prop := fun p q => MinInfDistCondition P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ pMemIdeal S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) ∧
        ∀ γ ∈ Γ, r (p.1, inrIdentity γ p.2) (q.1, inrIdentity γ q.2)) ∧ AnalyticOnNhd ℂ (σ p) (ball p.1 (infDist p.1 P)) ∧
      ∀ γ ∈ Γ, Set.EqOn (σ (p.1, inrIdentity γ p.2)) (fun t => inrIdentity γ (σ p t)) (ball p.1 (infDist p.1 P))) ∧
    ∀ A p q, JoinedIn (pMemIdeal S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ pMemIdeal S b o A ∧ y ∈ pMemIdeal S b o A) p q := by
  have hnot : ∀ p ∈ pMemIdeal S b o Set.univ, p.1 ∉ evalGt h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ pMemIdeal S b o Set.univ, 0 < infDist p.1 (evalGt h b o) := fun p hp => infDistPos hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ pMemIdeal S b o Set.univ, ∃ β : ℂ → ZModTailDistSigData G e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (evalGt h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (evalGt h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift G d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P r
  have aevalIff_2 : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ q, r p q → q ∈ pMemIdeal S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.tailGtIffFrame hP hn)⟩
  have agree : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := aevalIff_2 p hp q hr
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.tailGtIffFrame hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have subIsSymm : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).tailGtIffFrame hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ γ ∈ Γ, (p.1, inrIdentity γ p.2) ∈ pMemIdeal S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.intermediateFieldAlgebraicNumbers γ hγ _ hp.2⟩
  have inv : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, inrIdentity γ p.2)) (fun t => inrIdentity γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn
      (fun t ht => (analyticAtGtInrIdentity withReducibleInProof_5 hc hγ (h1 p hp t ht) (h3 p hp t ht)).continuousAt.continuousWithinAt)
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.intermediateFieldAlgebraicNumbers γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (inrIdentity γ) (h2 p hp).symm))
  refine ⟨fun p hp => ⟨⟨infDistLeInfDistAddDistDistEqNorm hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨subIsSymm p hp q hr, agree p hp q hr,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.tailGtIffFrame hP hn)).trans (congrArg (inrIdentity γ) hr.2)⟩⟩, h1 p hp, inv p hp⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  rintro A p q ⟨c, hcmImpl⟩
  have hu : ∀ t, c t ∈ pMemIdeal S b o Set.univ := fun t => ⟨trivial, (hcmImpl t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : smulSmulIMulIEq =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ pMemIdeal S b o A ∧ y ∈ pMemIdeal S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have c3Impl : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    c3Impl.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t b1Impl b2Impl b3Impl
  have hopImpl := infDistLeInfDistAddDistDistEqNorm hP hn (hnot _ (hu s)) b1Impl.le
  have hr : r (c s) (c t) :=
    ⟨hopImpl, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (hopImpl.tailGtIffFrame hP hn), b3Impl⟩ ⟨(hu t).2, b2Impl⟩ rfl)⟩
  exact ⟨.single ⟨hr, hcmImpl s, hcmImpl t⟩, .single ⟨subIsSymm _ (hu s) _ hr, hcmImpl t, hcmImpl s⟩⟩

@[reducible] def mulActionUniv_2 (b o : d → ℂ) : MulAction Γ (pMemIdeal S b o Set.univ) where
  smul γ x := ⟨(x.1.1, inrIdentity γ.1 x.1.2), trivial, hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, inrIdentity 1 x.1.2) = x.1 by rw [inrIdentityEqQ_5 withReducibleInProof_5])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, inrIdentity (γ.1 * δ.1) x.1.2) = (x.1.1, inrIdentity γ.1 (inrIdentity δ.1 x.1.2)) by
    rw [inrIdentityIdentity_2 withReducibleInProof_5 hc _ δ.2 x.2.2])
end

include withReducibleInProof_5 in
theorem adjoinIffDetMatrix (analyticOnNhdInProof_3 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4) (uniq : MvPolynomialSubgroupCondition_16) {h : MvPolynomial (Option d) ℂ} {S : Set (inrIdentitySubmodule G (Option d) e)}
    (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) {X r : ℝ} {y : d → ℂ} (hO : CardInrIdentityCondition X S Γ) (hNeInProof : ∀ u ∈ HsInProof, eval (mvPolynomialEqLam r y u) h ≠ 0) :
    (∀ u ∈ HsInProof, ∀ q, (mvPolynomialEqLam r y u, q) ∈ S → ∃ β, AnalyticOnNhdSubfieldCondition S r y β ∧ β u = q) ∧
    ∀ β, AnalyticOnNhdSubfieldCondition S r y β → (∀ β', AnalyticOnNhdSubfieldCondition S r y β' → ∀ γ ∈ Γ, β' I = inrIdentity γ (β I) → ∀ u ∈ HsInProof, β' u = inrIdentity γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β (u + m) = inrIdentity T (β u) := by
  classical
  have hact : ∀ β, AnalyticOnNhdSubfieldCondition S r y β → ∀ γ ∈ Γ, AnalyticOnNhdSubfieldCondition S r y fun u => inrIdentity γ (β u) := fun β hβ γ hγ =>
    ⟨fun u hu => analyticAtGtInrIdentity withReducibleInProof_5 hc hγ (hβ.1 u hu) (hβ.2 u hu), fun u hu => hc.intermediateFieldAlgebraicNumbers γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', AnalyticOnNhdSubfieldCondition S r y β → AnalyticOnNhdSubfieldCondition S r y β' → ∀ u ∈ HsInProof, β u = β' u → Set.EqOn β β' HsInProof :=
    fun β β' h1 h2 => uniq G _ e h S Γ hc ℂ HsInProof (mvPolynomialEqLam r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analyticOnNhdInProof_10 r y HsInProof).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I iMembership e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analyticOnNhdInProof_3 G _ e h S Γ hc _ (analyticOnNhdInProof_10 r y HsInProof) hNeInProof u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, hallImpl⟩ := hO (mvPolynomialEqLam r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, inrIdentity γ (β (I + j)) ∈ T := fun j =>
    hallImpl _ (by rw [← addIdentity_272 r y I j]; exact hβ.2 _ (addMembership_5 _ iMembership j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, inrIdentity (γ j) (β (I + j)) = inrIdentity (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ HsInProof, β (u + m) = inrIdentity ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => addMembership_5 u hu m,
      fun u hu => by rw [← addIdentity_272 r y u m]; exact hβ.2 _ (addMembership_5 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (addMembership_5 _ iMembership j) ?_
    rw [inrIdentityIdentity_2 withReducibleInProof_5 hc _ (hγ _) (hβ.2 _ (addMembership_5 _ iMembership j)), e0, inrIdentityEqQ_3 withReducibleInProof_5 hc (hγ _) (hβ.2 _ (addMembership_5 _ iMembership _)),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → inrIdentity (γ j) (β (I + j)) = inrIdentity (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β (u + m) = inrIdentity T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => inrIdentity (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end

theorem existsMvPolynomialSubgroup_2 (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (analyticOnNhdInProof_2 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5) (uniq : MvPolynomialSubgroupCondition_16) (mvPolynomialEqT : SubringMatrixCondition_3) (move : IsAlgClosedCharZeroCondition_3) (two : MeasurableSpaceMeasureCondition) (smImpl : MatrixCondition_3) (ch : EqvSymCondition) :
    ∃ C : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (inrIdentitySubmodule G d e)) (Γ : Subgroup (submoduleAddSubmonoid G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : submoduleInProof_9 G → submoduleInProof_9 G') (π : Γ →* submoduleAddSubmonoid G'),
    MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupSubmoduleAnalyticOnNhdGData S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (evalGt h b o).Finite → (evalGt h b o).Nonempty →
    EvalGtMvPolynomialCondition (evalGt h b o) ρ → 1 ≤ Y → ((evalGt h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → CardInrIdentityCondition Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → ZModTailDistSigData G e) (a : AnalyticOnNhdBallMapsToKroneckerData G') (k : ℕ), a.subalgebraSubring ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | BoundCondition InrInlCondition_2 k a (a.map (submoduleInProof_13 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', BoundCondition InrInlCondition_2 k a a' ∧ a'.β a'.c = submoduleInProof_13 (π γ) (f q.1) := by
  classical
  obtain ⟨C, two⟩ := two
  refine ⟨6 * C + 11, fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY logInProof_151 hρ hColMembership ⟨q₀, hq₀⟩ hj => ?_⟩
  have comapIffValuation : GaloisOrbitLemmas.submonoidEnd_2 h S := ⟨fun p hp => (hc.mem p hp).1, analyticOnNhdInProof_2 G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := existsEvalGtUniv withReducibleInProof_5 hc uniq mvPolynomialEqT b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ pMemIdeal S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [pMemIdeal]
  let act := mulActionUniv_2 withReducibleInProof_5 hc b o
  let el : pMemIdeal S b o Set.univ → AnalyticOnNhdBallMapsToKroneckerData G' := fun p => ⟨p.1.1, infDist p.1.1 (evalGt h b o), fun t => f (σ p.1 t).1⟩
  let r : pMemIdeal S b o Set.univ → pMemIdeal S b o Set.univ → Prop := fun p q =>
    MinInfDistCondition (evalGt h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : pMemIdeal S b o Set.univ) s, BoundCondition (MinInfDistCondition (evalGt h b o)) k x.1.1 s →
      ∃ y : pMemIdeal S b o Set.univ, y.1.1 = s ∧ BoundCondition r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, boundConditionIff.1 hs, boundConditionIff.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := boundConditionIff_2.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.tailGtIffFrame hP hn)⟩, rfl, boundConditionIff_2.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, coefficientNormInProof, -, coefficientNormMvPolynomial⟩ := hColMembership b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (pMemIdeal S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : pMemIdeal S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) coefficientNormInProof, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : pMemIdeal S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := smImpl Γ (pMemIdeal S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ maximalIdealIdentity (evalGt h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY logInProof_151 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' comapIffValuation hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := coefficientNormMvPolynomial q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have a4Impl : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨submonoidInProof, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (evalGt h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have inlInr_2 : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (evalGt h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : pMemIdeal S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).subalgebraSubring := fun x hx =>
    ⟨infDistPos hP hn (H1 _ x.2).1.1.1, hf.analyticAtGtPolynomial.comp (analyticOnNhdGt_2 (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, BoundCondition r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ BoundCondition InrInlCondition_2 k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← boundConditionIff.1 hy]; exact ⟨by simpa using inlInr_2, boundConditionIff.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := boundConditionIff_2.1 hy
      obtain ⟨a3, a4Impl⟩ := ih (by omega) x a1
      have ackBound_2 := (lipschitz_infDist_pt (evalGt h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at ackBound_2
      have ackBound_3 : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have b1Impl := a2.1.2.2
        have b2Impl := min_le_left (infDist x.1.1 (evalGt h b o)) (infDist y.1.1 (evalGt h b o))
        have b3Impl := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at b3Impl
        have b4Impl : 0 ≤ infDist x.1.1 (evalGt h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 ackBound_2).1, norm_nonneg x.1.1]
      exact ⟨ackBound_3, boundConditionIff_2.2 ⟨_, a4Impl, ok x (a3.trans (up k (by omega))), ok y (ackBound_3.trans (up _ hk)), a2.1.2.2, ackBound_2,
        fun t ht => congrArg (fun q : ZModTailDistSigData G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, BoundCondition r K f₀ (γ • x) → BoundCondition InrInlCondition_2 (K + 1) (el f₀) ((el x).map (submoduleInProof_13 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine boundConditionIff_2.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.zMod_5 γ _ ((H1 _ x.2).2.1 t ht)
    have a4Impl : σ (x.1.1, inrIdentity γ.1 x.1.2) t = inrIdentity γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, inrIdentity γ.1 x.1.2) t).1 = submoduleInProof_13 (π γ) (f (σ x.1 t).1)
    rw [a4Impl]
    exact a3
  have submoduleMatrix : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := inlInr_2.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ submoduleMatrix, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ submoduleMatrix t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (submonoidInProof.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : ZModTailDistSigData G e => submoduleInProof_13 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

end OptimalSubvarieties.ThetaGaloisOrbits
