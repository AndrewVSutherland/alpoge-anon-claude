import P.SiegelModularVarieties.UniformizingMaps.Lift
import P.SiegelModularVarieties.BoundedRealizations.CMembership

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.P
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition

theorem totalDegreeEqAeval : MvPolynomialSubgroupCondition_22 := fun coreInProof_10 d _ h f h0 hf hg =>
  mvPolynomialDistinct_6 h f (coreInProof_10 d h h0) hf fun a ha => hg a ha.1 ha.2.1 ha.2.2

theorem isOpenIsOpenLt : MvPolynomialSubgroupCondition_25 := by
  intro exactsSubmoduleIdentity analyticOnNhdInProof_3 G d e _ _ h S Γ hS f hf hNeInProof
  have hI : I ∈ HsInProof := by simp [HsInProof]
  have ho : IsOpen HsInProof := isOpen_lt continuous_const continuous_im
  obtain ⟨r, hr, 𝓑, b1Impl, b2Impl, b3Impl⟩ := hS.loc (f I) (hNeInProof I hI)
  have := fun σ (hσ : σ ∈ 𝓑) => analyticOnNhdInProof_3 G d e h S Γ hS f hf hNeInProof I hI _ ((b2Impl σ hσ).2 _ (mem_ball_self hr))
  choose! B B1Impl B2Impl MatrixDetCondition using this
  refine ⟨B '' 𝓑, b1Impl.image _, ?_, fun u hu q hq => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨B1Impl σ hσ, MatrixDetCondition σ hσ⟩
  obtain ⟨β, c1, c2, c3Impl⟩ := analyticOnNhdInProof_3 G d e h S Γ hS f hf hNeInProof u hu q hq
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := b3Impl _ (c3Impl I hI) (mem_ball_self hr)
  refine ⟨γ, hγ, B σ, ⟨σ, hσ, rfl⟩, ?_⟩
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ (fun t => inrIdentity γ (B σ t)) HsInProof := fun t ht =>
    (AnalyticAt.comp (g := submoduleInProof_13 γ) (f := fun t => (B σ t).1)
      ((exactsSubmoduleIdentity G _).2 γ ((hS.mem _ (MatrixDetCondition σ hσ t ht)).2 γ hγ)).1
      (analyticAt_fst.comp (B1Impl σ hσ t ht))).prod (analyticAt_snd.comp (B1Impl σ hσ t ht))
  have e2 : β I = inrIdentity γ (B σ I) := by rw [B2Impl σ hσ]; exact e1
  obtain ⟨W, hW, hi⟩ := hS.inj _ (c3Impl I hI)
  have t1 : ∀ᶠ t in 𝓝 I, (f t, β t) ∈ W := ((hf I hI).prod (c1 I hI)).continuousAt.eventually hW
  have t2 : ∀ᶠ t in 𝓝 I, (f t, inrIdentity γ (B σ t)) ∈ W :=
    ((hf I hI).prod (analyticAtGtPolynomial I hI)).continuousAt.eventually (by rw [e2] at hW; exact hW)
  rw [← c2]
  refine c1.eqOn_of_preconnected_of_eventuallyEq analyticAtGtPolynomial (convex_halfSpace_im_gt 0).isPreconnected hI ?_ hu
  filter_upwards [t1, t2, ho.mem_nhds hI] with t a1 a2 a3
  exact congrArg Prod.snd (hi ⟨c3Impl t a3, a1⟩ ⟨hS.intermediateFieldAlgebraicNumbers γ hγ _ (MatrixDetCondition σ hσ t a3), a2⟩ rfl)

section
variable {G : ℕ} {d e R : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)}
  {Γ : Subgroup (submoduleAddSubmonoid G)}

def valuationBound_9 (S : Set (inrIdentitySubmodule G d e)) (F : inrIdentitySubmodule G d e → R) (w : d → ℂ) : Set R := {v | ∃ q, (w, q) ∈ S ∧ F (w, q) = v}

theorem analyticOnNhdIdentity_2 (hS : MvPolynomialSubgroupMemZeroLocusData h S Γ) {F : inrIdentitySubmodule G d e → R} (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, inrIdentity γ p.2) = F p)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) : ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → ZModTailDistSigData G e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w r) ∧ ∀ x ∈ ball w r, (x, σ x) ∈ S) ∧
      ∀ x ∈ ball w r, valuationBound_9 S F x = (fun φ => φ x) '' ((fun σ y => F (y, σ y)) '' 𝓑) := by
  obtain ⟨r, hr, 𝓑, b1Impl, b2Impl, b3Impl⟩ := hS.loc w hw
  refine ⟨r, hr, 𝓑, b1Impl, b2Impl, fun x hx => Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, e1⟩ := b3Impl _ hq hx
    have e2 : q = inrIdentity γ (σ x) := e1
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [e2]
    exact (hF γ hγ _ ((b2Impl σ hσ).2 x hx)).symm
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ x, (b2Impl σ hσ).2 x hx, rfl⟩

theorem vIdentity_23 (fl : MvPolynomialSubgroupCondition_12) (hS : MvPolynomialSubgroupMemZeroLocusData h S Γ) {F : inrIdentitySubmodule G d e → R}
    (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, inrIdentity γ p.2) = F p) {a : ℂ → d → ℂ} (ha : lamInProof h a) :
    ∃ 𝓑 : Set (ℂ → inrIdentitySubmodule G d e), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Lift h S β) ∧
      ∀ u : ℂ, 0 < u.im → ∀ v ∈ valuationBound_9 S F (a u), ∃ β ∈ 𝓑, F (β u) = v := by
  obtain ⟨𝓑, b1Impl, b2Impl, b3Impl⟩ := fl G d e h S Γ hS a ha.1 ha.2.1
  refine ⟨(fun β u => (a u, β u)) '' 𝓑, b1Impl.image _, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨fun u hu => (ha.1 u hu).prod ((b2Impl β hβ).1 u hu), (b2Impl β hβ).2, ha.2.2⟩
  · rintro u hu _ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, β, hβ, rfl⟩ := b3Impl u hu q hq
    exact ⟨_, ⟨β, hβ, rfl⟩, (hF γ hγ _ ((b2Impl β hβ).2 u hu)).symm⟩
end

theorem valuationBoundImage_2 : DifferentiableOnExpCondition_2 := by
  intro _ coreInProof_10 fl _ G d e _ _ h S Γ hS F hA hF hE
  obtain ⟨P, P0, hP⟩ := mvPolynomialEqZero_28 h (valuationBound_9 S F) (coreInProof_10 d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, b1Impl, b2Impl, b3Impl⟩ := analyticOnNhdIdentity_2 hS hF hw
    refine ⟨r, hr, _, b1Impl.image _, ?_, b3Impl⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((b2Impl σ hσ).2 x hx))
      (analyticAt_id.prod ((b2Impl σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, b1Impl, b2Impl, b3Impl⟩ := vIdentity_23 fl hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (b2Impl β hβ)
    obtain ⟨M, hM⟩ := (b1Impl.image C).bddAbove
    refine ⟨|M|, fun u u1 primrecGtUnpair v hvImpl => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := b3Impl u (by linarith) v hvImpl
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 primrecGtUnpair).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem memValuationBound : MvPolynomialAnalyticOnNhdCondition_2 := by
  intro powBoundLeTrans coreInProof_9 k2Impl fl G d e _ _ h S Γ hS hc φ hA hF hL hE p₀ hp₀
  have hw := (hS.mem p₀ hp₀).1
  obtain ⟨c, hcvImpl⟩ := cMembership_3 relativeInequalityAtDet k2Impl h (valuationBound_9 S φ) (fun w hw => by
    obtain ⟨r, hr, 𝓑, b1Impl, b2Impl, b3Impl⟩ := analyticOnNhdIdentity_2 hS hF hw
    refine ⟨r, hr, _, b1Impl.image _, ?_, ?_, b3Impl⟩
    · obtain ⟨q, hq⟩ := powBoundLeTrans G d e h S Γ hS ⟨p₀, hp₀⟩ w hw
      have : φ (w, q) ∈ valuationBound_9 S φ w := ⟨q, hq, rfl⟩
      rw [b3Impl w (mem_ball_self hr)] at this
      exact Set.Nonempty.of_image ⟨_, this⟩
    · rintro _ ⟨σ, hσ, rfl⟩ x z t ht
      have l1 : AnalyticAt ℂ (fun s : ℂ => x + s • z) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have l2Impl : AnalyticAt ℂ (fun s : ℂ => (x + s • z, σ (x + s • z))) t :=
        l1.prod (AnalyticAt.comp (g := σ) (f := fun s : ℂ => x + s • z) ((b2Impl σ hσ).1 _ ht) l1)
      exact ⟨AnalyticAt.comp (g := φ) (f := fun s : ℂ => (x + s • z, σ (x + s • z)))
        (hA _ ((b2Impl σ hσ).2 _ ht)) (l2Impl.restrictScalars (𝕜 := ℝ)), hL _ t l2Impl
        ((l1.continuousAt.eventually (isOpen_ball.mem_nhds ht)).mono fun s hs => (b2Impl σ hσ).2 _ hs)⟩)
    (fun a ha ε hε => by
      obtain ⟨𝓑, b1Impl, b2Impl, b3Impl⟩ := vIdentity_23 fl hS hF ha
      choose! Y hY using fun β (hβ : β ∈ 𝓑) => hE β (b2Impl β hβ) ε hε
      obtain ⟨M, hM⟩ := (b1Impl.image Y).bddAbove
      refine ⟨max M 1, fun u u1 primrecGtUnpair v hvImpl => ?_⟩
      obtain ⟨β, hβ, rfl⟩ := b3Impl u (lt_of_lt_of_le one_pos ((le_max_right _ _).trans primrecGtUnpair)) v hvImpl
      exact hY β hβ u u1 ((hM ⟨β, hβ, rfl⟩).trans ((le_max_left _ _).trans primrecGtUnpair))) _ hw
  obtain ⟨r, hr, 𝓑, b1Impl, b2Impl, b3Impl⟩ := analyticOnNhdIdentity_2 hS hF hw
  have ex : ∃ σ ∈ 𝓑, ∃ x ∈ ball p₀.1 r, ∀ᶠ y in 𝓝 x, φ (y, σ y) = c := by
    by_contra hn
    have hUo : IsOpen {w | MvPolynomial.eval w h ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
    obtain ⟨y, a1, a2, a3⟩ := ((specIdentity isOpen_ball b1Impl.toFinset (fun σ y => φ (y, σ y) ≠ c) (fun σ hσ x hx => by
      have hσ' := b1Impl.mem_toFinset.1 hσ
      refine ⟨fun k => ContinuousAt.eventually_ne (ContinuousAt.comp (g := φ) (f := fun y => (y, σ y))
        (hA _ ((b2Impl σ hσ').2 x hx)).continuousAt
        (continuousAt_id.prodMk ((b2Impl σ hσ').1 x hx).continuousAt)) k, fun k => hn ⟨σ, hσ', x, hx, ?_⟩⟩
      simpa using k) _ (mem_ball_self hr)).and_eventually
        (Filter.Eventually.and (ball_mem_nhds _ hr) (hUo.mem_nhds hw))).exists
    have := hcvImpl y a3
    rw [b3Impl y a2] at this
    obtain ⟨_, ⟨σ, hσ, rfl⟩, k⟩ := this
    exact a1 σ (b1Impl.mem_toFinset.2 hσ) k
  obtain ⟨σ, hσ, x, hx, ev⟩ := ex
  have all := coreInProof_9 G d e h S Γ hS hc (fun p => ((φ p - c : ℝ) : ℂ))
    (fun p hp => AnalyticAt.comp (g := ofRealCLM) (f := fun p => φ p - c) (ofRealCLM.analyticAt _)
      ((hA p hp).sub analyticAt_const))
    ⟨x, σ, ((b2Impl σ hσ).1 x hx).continuousAt, by
      filter_upwards [ev, isOpen_ball.mem_nhds hx] with y a1 a2
      exact ⟨(b2Impl σ hσ).2 y a2, by rw [a1, sub_self, ofReal_zero]⟩⟩
  intro q hq
  have e1 := ofReal_eq_zero.1 (all p₀ hp₀)
  have e2 := ofReal_eq_zero.1 (all q hq)
  linarith

end OptimalSubvarieties.UniformizingMaps.P
