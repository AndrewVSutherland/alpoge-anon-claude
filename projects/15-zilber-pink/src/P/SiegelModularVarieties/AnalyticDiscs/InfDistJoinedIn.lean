import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.StabEqv
import P.SiegelModularVarieties.BoundedRealizations.ArithmeticAction
import P.SiegelModularVarieties.SiegelSpaceAction.Polynomial
import P.SiegelModularVarieties.AnalyticDiscs.JoinedInAnalyticAtConst
import P.SiegelModularVarieties.AnalyticDiscs.AnalyticAtMvPolynomial
import P.SiegelModularVarieties.AnalyticDiscs.Coord
import P.SiegelModularVarieties.AnalyticDiscs.MulActionUniv
import P.SiegelModularVarieties.AnalyticDiscs.IsOpenMemTarget

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.PbImpl
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv smulSmulIMulIEq submonoidEnd_2 maximalIdealIdentity MinInfDistCondition boundConditionIff boundConditionIff_2 infDistPos infDistLeInfDistAddDistDistEqNorm analyticOnNhdInProof_10 addIdentity_272 addMembership_5 iMembership)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)

def SubgroupCardCondition {g : MatrixMvPolynomialMatrixZeroLocus} {d e : Type} (S : Set (inrIdentitySubmodule g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ g.X
theorem memOneMem {g : MatrixMvPolynomialMatrixZeroLocus} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule g d e)} {Γ : Subgroup (submoduleAddSubmonoid g)}
    (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) : SubgroupCardCondition S := fun p hp => (hc.mem p hp).2 1 Γ.one_mem
theorem analyticOnNhdInProof_2 : MonodromyFramework.MvPolynomialSubgroupCondition_5 := MonodromyFramework.H.memBallSelfSwap MonodromyFramework.exactsSubmoduleIdentity
theorem analyticOnNhdInProof_3 : MonodromyFramework.MvPolynomialSubgroupCondition_4 := MonodromyFramework.H.haveIConvex MonodromyFramework.exactsSubmoduleIdentity analyticOnNhdInProof_2
theorem analyticOnNhdSubmodule {g : MatrixMvPolynomialMatrixZeroLocus} (γ : submoduleAddSubmonoid g) : AnalyticOnNhd ℂ (submoduleInProof_13 γ) g.X := fun v h => ((MonodromyFramework.exactsSubmoduleIdentity g v).2 γ h).1
theorem submoduleMembership_82 {g : MatrixMvPolynomialMatrixZeroLocus} (γ : submoduleAddSubmonoid g) {v : submoduleInProof_9 g} (h : v ∈ g.X) : submoduleInProof_13 γ v ∈ g.X := (((MonodromyFramework.exactsSubmoduleIdentity g v).2 γ h).2.2.2 1).1
theorem submoduleIdentity_82 {g : MatrixMvPolynomialMatrixZeroLocus} (γ δ : submoduleAddSubmonoid g) {v : submoduleInProof_9 g} (h : v ∈ g.X) : submoduleInProof_13 (γ * δ) v = submoduleInProof_13 γ (submoduleInProof_13 δ v) :=
  (((MonodromyFramework.exactsSubmoduleIdentity g v).2 δ h).2.2.2 γ).2
theorem submoduleEqV_2 {g : MatrixMvPolynomialMatrixZeroLocus} (v : submoduleInProof_9 g) : submoduleInProof_13 1 v = v := (MonodromyFramework.exactsSubmoduleIdentity g v).1
def MvPolynomialSubgroupCondition_16 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → ZModTailDistSigData g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def SubringMatrixCondition_3 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → ZModTailDistSigData g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def MvPolynomialSubgroupCondition_17 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)) (b o : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → IsPreconnected S → (∀ o, eval o D ≠ 0 → EvalGtNcardCondition h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q')
def MvPolynomialSubgroupCondition_42 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)) (b o : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → (evalGt h b o).Finite → (evalGt h b o).Nonempty →
  ∃ σ : ℂ × ZModTailDistSigData g e → ℂ → ZModTailDistSigData g e, let P := evalGt h b o
    let el : ℂ × ZModTailDistSigData g e → AnalyticOnNhdBallMapsToKroneckerData g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × ZModTailDistSigData g e → ℂ × ZModTailDistSigData g e → Prop := fun p q => MinInfDistCondition P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ pMemIdeal S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ InrInlCondition_2 (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, inrIdentity γ p.2) (q.1, inrIdentity γ q.2)) ∧
      ∀ γ ∈ Γ, InrInlCondition_2 (el (p.1, inrIdentity γ p.2)) ((el p).valuationStrictBound γ)) ∧
    ∀ A p q, JoinedIn (pMemIdeal S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ pMemIdeal S b o A ∧ y ∈ pMemIdeal S b o A) p q
def MvPolynomialSubgroupCondition_41 : Prop := ∃ C : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) (b o : d → ℂ) (ρ Y : ℝ), MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupCardCondition S → (evalGt h b o).Finite →
  (evalGt h b o).Nonempty → EvalGtMvPolynomialCondition (evalGt h b o) ρ → 1 ≤ Y → ((evalGt h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  CardInrIdentityCondition Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : AnalyticOnNhdBallMapsToKroneckerData g) (k : ℕ), a.subalgebraSubring ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | BoundCondition InrInlCondition_2 k a (a.valuationStrictBound γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', BoundCondition InrInlCondition_2 k a a' ∧ a'.β a'.c = submoduleInProof_13 γ q.1

theorem toPIdentity : MvPolynomialSubgroupCondition_16 := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem lift : SubringMatrixCondition_3 := by
  intro g d e _ _ h S Γ hc c R f hR hf hNeInProof q hq
  have hI : ∀ u ∈ HsInProof, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ HsInProof, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have hR0Impl : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ HsInProof := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have hIH : I ∈ HsInProof := by show 0 < I.im; simp
  obtain ⟨β, hβ, filterInProof_54, hWittVectorIdentity⟩ := analyticOnNhdInProof_3 g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => hNeInProof _ (hφ u hu)) I hIH q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [hR0Impl] using filterInProof_54,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := hWittVectorIdentity _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem analyticAtInrIdentity {g : MatrixMvPolynomialMatrixZeroLocus} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : submoduleAddSubmonoid g)
    {σ : E → ZModTailDistSigData g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ g.X) :
    AnalyticAt ℂ (fun y => inrIdentity γ (σ y)) x :=
  ((analyticOnNhdSubmodule γ _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem analyticOnNhdIdentity {g : MatrixMvPolynomialMatrixZeroLocus} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (inrIdentitySubmodule g d e)} {Γ : Subgroup (submoduleAddSubmonoid g)} (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (hH : SubgroupCardCondition S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → ZModTailDistSigData g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => inrIdentity γ (σ x), fun x hx => analyticAtInrIdentity γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.intermediateFieldAlgebraicNumbers γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem move : SiegelModularVarieties.GaloisOrbitLemmas.IsAlgClosedCharZeroCondition_3 := SiegelModularVarieties.GaloisOrbitLemmas.pushEvalGt SiegelModularVarieties.GaloisOrbitLemmas.evalIsCoveringMapRestrictPreimage SiegelModularVarieties.GaloisOrbitLemmas.leDivIffMax

theorem isHomogeneousDvdCastRingHom : MvPolynomialSubgroupCondition_17 := by
  have uniqInProof_4 := SiegelModularVarieties.GaloisOrbitLemmas.rootMove SiegelModularVarieties.SequenceOfBlowupsCondition.isPathConnectedIsConnected SiegelModularVarieties.GaloisOrbitLemmas.hcardEvalGt SiegelModularVarieties.GaloisOrbitLemmas.analyticAtMvPolynomial move
  have uniqInProof_3 := SiegelModularVarieties.GaloisOrbitLemmas.isPreconnectedOfForallPairEvalGt
  have uniqInProof_2 := SiegelModularVarieties.GaloisOrbitLemmas.hrankRank SiegelModularVarieties.GaloisOrbitLemmas.evalIsCoveringMapRestrictPreimage SiegelModularVarieties.GaloisOrbitLemmas.hcardEvalGt
  intro g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have comapIffValuation : submonoidEnd_2 h S := ⟨fun p hp => (hc.mem p hp).1, analyticOnNhdInProof_2 g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := comapIffValuation.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → ZModTailDistSigData g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := analyticOnNhdIdentity hc hH (comapIffValuation.1 p hp)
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
  let ValuationTacticClass : inrIdentitySubmodule g d e → ZModTailDistSigData g e → Prop := fun p q1Impl =>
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

theorem univEvalGt : MvPolynomialSubgroupCondition_42 := by
  intro g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ pMemIdeal S b o Set.univ, p.1 ∉ evalGt h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ pMemIdeal S b o Set.univ, 0 < infDist p.1 (evalGt h b o) := fun p hp => infDistPos hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ pMemIdeal S b o Set.univ, ∃ β : ℂ → ZModTailDistSigData g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (evalGt h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (evalGt h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have aevalIff_2 : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ q, r p q → q ∈ pMemIdeal S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.tailGtIffFrame hP hn)⟩
  have agree : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := aevalIff_2 p hp q hr
    toPIdentity g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.tailGtIffFrame hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have subIsSymm : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).tailGtIffFrame hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ γ ∈ Γ, (p.1, inrIdentity γ p.2) ∈ pMemIdeal S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.intermediateFieldAlgebraicNumbers γ hγ _ hp.2⟩
  have analyticAtGtPolynomial : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ γ : submoduleAddSubmonoid g,
      AnalyticOnNhd ℂ (fun t => inrIdentity γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    analyticAtInrIdentity γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ pMemIdeal S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, inrIdentity γ p.2)) (fun t => inrIdentity γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    toPIdentity g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (analyticAtGtPolynomial p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.intermediateFieldAlgebraicNumbers γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (inrIdentity γ) (h2 p hp).symm))
  have ok : ∀ p ∈ pMemIdeal S b o Set.univ, (el p).subalgebraSubring := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨infDistLeInfDistAddDistDistEqNorm hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨subIsSymm p hp q hr,
    ⟨ok p hp, ok q (aevalIff_2 p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.tailGtIffFrame hP hn)).trans (congrArg (inrIdentity γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (analyticAtGtPolynomial p hp γ t ht),
      fun t ht => hH _ (hc.intermediateFieldAlgebraicNumbers γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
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

theorem inrIdentityEqQ_2 {g : MatrixMvPolynomialMatrixZeroLocus} {e : Type} {q : ZModTailDistSigData g e} : inrIdentity 1 q = q := by
  rw [inrIdentity, submoduleEqV_2]
theorem inrIdentityIdentity {g : MatrixMvPolynomialMatrixZeroLocus} {e : Type} {q : ZModTailDistSigData g e} (hq : q.1 ∈ g.X) (γ δ : submoduleAddSubmonoid g) :
    inrIdentity (γ * δ) q = inrIdentity γ (inrIdentity δ q) := by
  rw [inrIdentity, inrIdentity, inrIdentity, submoduleIdentity_82 γ δ hq]

@[reducible] def mulActionUniv {g : MatrixMvPolynomialMatrixZeroLocus} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (inrIdentitySubmodule g d e)} {Γ : Subgroup (submoduleAddSubmonoid g)} (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (hH : SubgroupCardCondition S) (b o : d → ℂ) :
    MulAction Γ (pMemIdeal S b o Set.univ) where
  smul γ x := ⟨(x.1.1, inrIdentity γ.1 x.1.2), trivial, hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, inrIdentity 1 x.1.2) = x.1 by rw [inrIdentityEqQ_2])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, inrIdentity (γ.1 * δ.1) x.1.2) = (x.1.1, inrIdentity γ.1 (inrIdentity δ.1 x.1.2)) by
    rw [inrIdentityIdentity (q := x.1.2) (hH _ x.2.2)])

theorem xMemSpan : MvPolynomialSubgroupCondition_41 := by
  classical
  obtain ⟨C, two⟩ := SiegelModularVarieties.GaloisOrbitLemmas.leDivIffNcard SiegelModularVarieties.GaloisOrbitLemmas.boundConditionFlat SiegelModularVarieties.GaloisOrbitLemmas.starRingEndMulConj
  have smImpl := SiegelModularVarieties.GaloisOrbitLemmas.intermediateFieldBoundCondition SiegelModularVarieties.GaloisOrbitLemmas.boundConditionFlat
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY logInProof_151 hρ hColMembership ⟨q₀, hq₀⟩ hj => ?_⟩
  have comapIffValuation : submonoidEnd_2 h S := ⟨fun p hp => (hc.mem p hp).1, analyticOnNhdInProof_2 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := univEvalGt g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ pMemIdeal S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [pMemIdeal]
  let act := mulActionUniv hc hH b o
  let el : pMemIdeal S b o Set.univ → AnalyticOnNhdBallMapsToKroneckerData g := fun p => ⟨p.1.1, infDist p.1.1 (evalGt h b o), fun t => (σ p.1 t).1⟩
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
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨submonoidInProof, G2⟩ := key
  have adj : ∀ x y, r x y → InrInlCondition_2 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, BoundCondition r k f₀ (γ • x) → BoundCondition InrInlCondition_2 (k + 1) (el f₀) ((el x).valuationStrictBound γ.1) :=
    fun k γ x a => boundConditionIff_2.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (submonoidInProof.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : ZModTailDistSigData g e => submoduleInProof_13 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

theorem impAckBound : MvPolynomialSubgroupCondition_31 := xMemSpan.imp fun _ H g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 =>
  H g d e h S Γ b o ρ Y hc (memOneMem hc) a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 (isHomogeneousDvdCastRingHom g d e h Δ S Γ b o hc (memOneMem hc) hS h1 h2)

variable {g : MatrixMvPolynomialMatrixZeroLocus}
theorem colIdentityIdentity {e : Type} (γ δ : submoduleAddSubmonoid g) (q : ZModTailDistSigData g e) (hq : q.1 ∈ g.X) : inrIdentity (γ * δ) q = inrIdentity γ (inrIdentity δ q) := inrIdentityIdentity hq γ δ
theorem inrIdentityEqQ {e : Type} (γ : submoduleAddSubmonoid g) (q : ZModTailDistSigData g e) (hq : q.1 ∈ g.X) : inrIdentity γ⁻¹ (inrIdentity γ q) = q := by
  rw [← colIdentityIdentity _ _ _ hq, inv_mul_cancel, inrIdentityEqQ_2]
theorem analyticOnNhdGt_2 {e : Type} [Fintype e] {β : ℂ → ZModTailDistSigData g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem colIdentity : submoduleInProof_70 := by
  classical
  intro g d e _ _ h S Γ X r y hS hO hNeInProof
  have hH := memOneMem hS
  have hact : ∀ β, AnalyticOnNhdSubfieldCondition S r y β → ∀ γ ∈ Γ, AnalyticOnNhdSubfieldCondition S r y fun u => inrIdentity γ (β u) := fun β hβ γ hγ =>
    ⟨((analyticOnNhdSubmodule γ).comp (analyticOnNhdGt_2 hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.intermediateFieldAlgebraicNumbers γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', AnalyticOnNhdSubfieldCondition S r y β → AnalyticOnNhdSubfieldCondition S r y β' → ∀ u ∈ HsInProof, β u = β' u → Set.EqOn β β' HsInProof :=
    fun β β' h1 h2 => toPIdentity g _ e h S Γ hS ℂ HsInProof (mvPolynomialEqLam r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analyticOnNhdInProof_10 r y HsInProof).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I iMembership e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analyticOnNhdInProof_3 g _ e h S Γ hS _ (analyticOnNhdInProof_10 r y HsInProof) hNeInProof u hu q hq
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
    rw [colIdentityIdentity _ _ _ (hH _ (hβ.2 _ (addMembership_5 _ iMembership j))), e0, inrIdentityEqQ _ _ (hH _ (hβ.2 _ (addMembership_5 _ iMembership _))),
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

end PureShimura.MonodromyBounds.PbImpl
