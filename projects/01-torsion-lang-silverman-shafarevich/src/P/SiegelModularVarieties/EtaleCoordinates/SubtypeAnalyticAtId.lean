import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem hconnInProof : SubmoduleSizeNumberFieldCondition := by
  intro c1 coreInProof_11 coreInProof_31 coreInProof_4 b1Impl b2Impl coreInProof_19 coreInProof_26 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, hdetImpl, honeImpl, hCore_33, isLeftInProof_7⟩ := coreInProof_4 g m d1 d2 U v1 C α ρ a X
  have h6Impl := coreInProof_31 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨primrecGtUnpair, hu2, hsum, hMulIdentity_16, hmem⟩ := b1Impl (d1 ⊕ d2) (nonUnitalSubalgebra g) X.c a X.Δ X.D X.constantCoeffEqAlgebraMap han hdetImpl honeImpl hCore_33
  have hw0 : a primrecGtUnpair ∈ X.D := X.constantCoeffEqAlgebraMap.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a primrecGtUnpair), w ∈ X.D := X.constantCoeffEqAlgebraMap.isOpenInProof.mem_nhds hw0
  have hHt := b2Impl (d1 ⊕ d2) (nonUnitalSubalgebra g) X.c X.D _ X.constantCoeffEqAlgebraMap.isOpenInProof X.constantCoeffEqAlgebraMap.conv han hdetImpl hmem ⟨a primrecGtUnpair, hw0, honeImpl primrecGtUnpair hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → ZModTailDistSigData g (nonUnitalSubalgebra g × nonUnitalSubalgebra g) := fun w => (X.s w, fun e => X.idealIdentity w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.qDvdAeval w hw).prod (analyticAt_pi_iff.2 fun e => X.measureInProof_7 e.1 e.2 w hw)
  have aevalElim_16 : ∀ w ∈ X.D, SubMatrixRelEqCases U X.Q w (σ w) := fun w hw =>
    ⟨(X.aevalNeEval w hw).1, C.sub (X.eventuallyAllMemMem w hw).1, fun j => by
      have := (X.aevalNeEval w hw).2 j
      rw [← (h6Impl w hw).1] at this
      exact this⟩
  have hsh : ∀ w ∈ X.D, (w, σ w) ∈ openPartialHomeomorphEqTarget U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.constantCoeffEqAlgebraMap.isOpenInProof.mem_nhds hw) aevalElim_16⟩
  obtain ⟨Γ, hΓ, hcov⟩ := coreInProof_11 g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a primrecGtUnpair, σ (a primrecGtUnpair)) (hsh _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (openPartialHomeomorphEqTarget U X.Q) (a primrecGtUnpair, σ (a primrecGtUnpair)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.constantCoeffEqAlgebraMap.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a primrecGtUnpair, σ (a primrecGtUnpair))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hsh w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have mvPowerSeriesPderiv : ∀ p ∈ connectedComponentIn (openPartialHomeomorphEqTarget U X.Q) (a primrecGtUnpair, σ (a primrecGtUnpair)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (hsh _ hw0)
  have hg0 : AnalyticOnNhdMatrixCondition ℂ X.idealIdentity {a primrecGtUnpair} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.measureInProof_7 i j _ hw0
  have hvImpl : ∀ i : d2, ev (sym (α primrecGtUnpair)) (subringIdentity X.c (.inr i) (a primrecGtUnpair)) = 0 := fun i => by
    have hz := (h6Impl _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [isLeftInProof_7 _ hw0 _ hz.2, ← (X.val primrecGtUnpair hu2).1]
    exact coreInProof_19 g _ X.idealIdentity X.σ _ _ hg0 (X.analyticOnNhdInProof_5 _ hw0) (hD.mono fun w hw => (h6Impl w hw).2.1) (X.eventuallyAllMemMem _ hw0).2.1 hz.1
  obtain ⟨E, hE, logHeightLeFinrank⟩ := coreInProof_26 g d1 d2 (sym (α primrecGtUnpair)) (fun i => subringIdentity X.c i (a primrecGtUnpair))
    (fun i => deriv (fun t => a t i) primrecGtUnpair) hvImpl hsum (X.matrixEqExp primrecGtUnpair hu2)
  refine ⟨primrecGtUnpair, hu2, _, Γ, _, E, hΓ, hcov, hconn, mvPowerSeriesPderiv, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, hMulIdentity_16, ?_, hE, logHeightLeFinrank⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.idealIdentity (a primrecGtUnpair) hcov hconn.isPreconnected hΓ mvPowerSeriesPderiv (X.qDvdAeval _ hw0).continuousAt hg0
    (by rw [X.valuationBound_9 primrecGtUnpair hu2]; exact (X.val primrecGtUnpair hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.eventuallyAllMemMem w hw).1, hHt w hw⟩)

def PderivGtCondition.subtypeAnalyticAtId {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g))
    (h : ∀ p ∈ S, p.2.1 ∈ submoduleInProof_11 g) : PderivGtCondition S Γ g where
  pr := id
  π := Γ.subtype
  analyticAtGtPolynomial := fun p hp => ⟨analyticAt_id, h p hp⟩
  zMod_5 := fun _ _ _ => rfl

theorem coreMon : submoduleMatrix_73 := by
  intro j1Impl core mon coreInProof_8 coreInProof_16 a3 coreInProof_44 t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨primrecGtUnpair, hu2, S, Γ, 𝔥, E, -, hcov, hconn, mvPowerSeriesPderiv, hgr, -, hMulIdentity_16, groupInProof_3, hE, logHeightLeFinrank⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (PderivGtCondition.subtypeAnalyticAtId S Γ fun p hp => hU (mvPowerSeriesPderiv p hp))
  have hinImpl : ∀ u ∈ X.Δ, α u ∈ (fun p : inrIdentitySubmodule g (d1 ⊕ d2) (nonUnitalSubalgebra g × nonUnitalSubalgebra g) =>
      (PderivGtCondition.subtypeAnalyticAtId S Γ fun p hp => hU (mvPowerSeriesPderiv p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.constantCoeffEqAlgebraMap.maps hu)).1, X.valuationBound_9 u hu⟩
  have hH : sym (α primrecGtUnpair) ∈ pNeEval g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨primrecGtUnpair, X.sub hu2, 𝔫, hn.sp, hn.normal _ (hinImpl _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.constantCoeffEqAlgebraMap.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (hinImpl u hu) _ (hinImpl _ hu2)
  · have hr : (PderivGtCondition.subtypeAnalyticAtId S Γ fun p hp => hU (mvPowerSeriesPderiv p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (matrixSymplecticGroup g ℚ)) hMulIdentity_16
      (fun γ hγ b hb => groupInProof_3 γ hγ 𝔥 b hMulIdentity_16 fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((coreInProof_8 g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (castAddNatAdd (α primrecGtUnpair)) _ (j1Impl g _ hH).2.1 ((coreInProof_16 g 𝔫).2 hn.sp) (coreInProof_16 g 𝔫).1 (hn.normal _ (hinImpl _ hu2))
    have h4 := coreInProof_44 g _ hH (submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ)) ⊓ pp (castAddNatAdd (α primrecGtUnpair))) E inf_le_right
      (fun c hc => logHeightLeFinrank _ (h2 c (h3 hc)))
    omega

theorem hconnInProof_2 : AnalyticAtCondition_8 := by
  intro coreInProof_16 addLePow coreInProof_25 coreInProof_28 t3Impl univPiFinset g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := addLePow g m U α C hα hnc
  obtain ⟨R⟩ := coreInProof_25 g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := coreInProof_28 g m s t U _ C α ρ a hP R
  obtain ⟨primrecGtUnpair, hu2, 𝔫, hspImpl, hNormalIdentity, logHeightLeFinrank, hdim⟩ := univPiFinset g m s t U _ C α ρ a hU hP X
  have h := t3Impl g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.analyticOnNhdBall (fun u hu => hU (C.sub (hP.mem hu)))
    primrecGtUnpair hu2 hNormalIdentity (coreInProof_16 g 𝔫).1 logHeightLeFinrank
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, hspImpl, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem hconnRange : SubmoduleConditionSubgroupCondition := by
  intro j1Impl hValuationSubringGtPowerSeries k5 coreInProof_32 coreInProof_36 coreInProof_8 g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : inrIdentitySubmodule g d e => X.pr p.2.1) '' S with hT
  let A : Set (matrixSymplecticGroup g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (castAddNatAdd v - castAddNatAdd v').map l}
  obtain ⟨⟨L, hL⟩, fIdentity⟩ := coreInProof_8 g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (matrixSymplecticGroup g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(coreInProof_36 g' X.π.range _ l).2 ?_, (coreInProof_36 g' X.π.range _ l).1 (k5 g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : MatrixMatrixCondition (castAddNatAdd (X.pr q.2.1)) := (j1Impl g' _ (X.analyticAtGtPolynomial q hq).2).2.1.2.1
    have h2 : MatrixMatrixCondition (castAddNatAdd (X.pr q'.2.1)) := (j1Impl g' _ (X.analyticAtGtPolynomial q' hq').2).2.1.2.1
    unfold MatrixMatrixCondition at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      castAddNatAdd v - castAddNatAdd v' ∈ submoduleInProof_81 (LieSubalgebra.lieSpan ℚ (matrixSymplecticGroup g' ℚ) A : Set (matrixSymplecticGroup g' ℚ)) := fun v hvImpl v' hv' =>
    (coreInProof_32 g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, hvImpl, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (matrixSymplecticGroup g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, hvImpl, v', hv', l, rfl⟩
    have := (coreInProof_32 g' _ _).1 (hm v hvImpl v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (fIdentity c ((hL c).1 (hle hc)).2).1
      have := hk (castAddNatAdd (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((hValuationSubringGtPowerSeries g').2.2 _).2 _ (X.analyticAtGtPolynomial q hq).2, ← X.zMod_5 δ q hq]
      exact hdiff _ ⟨_, hcov.intermediateFieldAlgebraicNumbers δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end SiegelModularVarieties.SequenceOfBlowupsCondition
