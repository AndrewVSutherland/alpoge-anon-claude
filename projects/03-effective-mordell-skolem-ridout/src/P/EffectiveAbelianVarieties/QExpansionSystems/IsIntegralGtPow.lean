import P.EffectiveAbelianVarieties.HermiteReduction.IsCompactDomainCondition
import P.EffectiveAbelianVarieties.QExpansionSystems.MvPolynomialIffClosure
import P.EffectiveAbelianVarieties.QExpansionSystems.PMemClosure
import P.EffectiveAbelianVarieties.QExpansionSystems.CardElim

namespace QExpansionSystems

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ → ι}

private def presheafIdentity (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem reducedDistinct {p : ι → ℂ} (hp : p ∈ X.coneImpl) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ presheafIdentity X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', finiteIndexInProof, hAevalIffEval, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', finiteIndexInProof), mul_ne_zero hc hc', hAevalIffEval, by rw [presheafIdentity, h, smul_smul]⟩

private theorem analyticAtPresheafIdentity (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (presheafIdentity X s) x :=
  analyticAt_fst.smul ((X.analyticOnNhdValue s _ hx).comp analyticAt_snd)

private theorem presheafIdentityMemCone {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, presheafIdentity X s z ∈ X.coneImpl := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2, z.1, h1, rfl⟩

private theorem coneMembership (hX : X.ReducedHasDerivAtCondition id) (hχ : X.IsCompactDomainCondition χ) :
    ∀ p ∈ X.coneImpl, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.coneImpl) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := reducedDistinct hp
  have hd := X.hReducedSubsetDomain hξ
  refine ⟨presheafIdentity X s, (c, ξ), analyticAtPresheafIdentity s hd, rfl, presheafIdentityMemCone hc hd, ?_⟩
  rintro ⟨a, w⟩ hvImpl
  have hg := (X.analyticOnNhdValue s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (presheafIdentity X s) (c, ξ) = _ from hφ.fderiv] at hvImpl
    simpa using hvImpl
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem pMemCone [Finite γ] [Nonempty γ] (hχ : X.IsCompactDomainCondition χ) :
    ∀ p ∈ closure X.coneImpl, (∀ c, p (χ c) ≠ 0) → p ∈ X.coneImpl := by
  intro p hp h0
  obtain ⟨δ, hδ, integerInProof_21⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm hMinpolyIdentity using fun s => (hK s).exists_forall_le' ((X.analyticOnNhdValue s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, presheafIdentity X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (analyticAtPresheafIdentity s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 integerInProof_21, lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨hq1Impl, hq2Impl⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := reducedDistinct hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 hq1Impl c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (hMinpolyIdentity s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt hq2Impl))

private theorem evalEqZero_79 (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.coneImpl, (∀ᶠ q in 𝓝[X.coneImpl] p, eval q G = 0) → ∀ q ∈ X.coneImpl, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := reducedDistinct hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.hReducedSubsetDomain hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (presheafIdentity X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (analyticAtPresheafIdentity s hx.2)
  rw [h, smul_smul]
  change eval (presheafIdentity X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(analyticAtPresheafIdentity s hd).continuousAt, presheafIdentityMemCone hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.isIntegralGtPow_2 {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)
    (hX : X.ReducedHasDerivAtCondition id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.IsCompactDomainCondition χ) {p : ι → ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (systemInProof B) →
      (∀ q ∈ X.coneImpl, eval q G = 0) → eval p G = 0) : p ∈ X.coneImpl := by
  have ne (c : γ) : ∃ q ∈ X.coneImpl, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : systemInProof B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ systemInProof B) (isHomogeneous_X_pow _ _) fun q hq => by simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := mvPolynomialIffClosure (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := systemInProof B) (T := X.coneImpl) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (coneMembership hX hχ) ne (pMemCone hχ) evalEqZero_79 (mvPolynomialSingle σ ι S B X)
  exact pMemCone hχ p
    (pMemClosure hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end QExpansionSystems
