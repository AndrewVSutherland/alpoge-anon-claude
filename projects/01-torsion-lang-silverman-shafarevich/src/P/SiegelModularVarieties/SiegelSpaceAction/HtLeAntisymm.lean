import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private def BallAnalyticAtCondition (S : Finset ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ relativeInequalityAtDet f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t

private def smoothTransitionLog (S : Finset ℂ) (c z : ℂ) : ℝ :=
  ∑ a ∈ S, Real.log ‖z - a‖ - ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹

private lemma continuousAtInProof_10 {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : BallAnalyticAtCondition S ψ) {t0 : ℂ} (ht0Impl : t0 ∉ S) : ContinuousAt ψ t0 := by
  obtain ⟨r, hr, 𝓕, hfin, hbound, hHbound_13⟩ := hloc t0 ht0Impl
  obtain ⟨pairIdentity, rEqZero, -⟩ := hHbound_13 t0 (mem_ball_self hr)
  have hNeInProof : hfin.toFinset.Nonempty := ⟨pairIdentity, hfin.mem_toFinset.2 rEqZero⟩
  have heq : (fun t => hfin.toFinset.sup' hNeInProof fun f => f t) =ᶠ[𝓝 t0] ψ := by
    filter_upwards [ball_mem_nhds t0 hr] with t ht
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun f hf => (hbound f (hfin.mem_toFinset.1 hf) t ht).2.2
    · obtain ⟨f, hf, hft⟩ := hHbound_13 t ht
      rw [← hft]
      exact Finset.le_sup' (fun g : ℂ → ℝ => g t) (hfin.mem_toFinset.2 hf)
  refine ContinuousAt.congr ?_ heq
  exact ContinuousAt.finset_sup'_apply hNeInProof fun f hf =>
    (hbound f (hfin.mem_toFinset.1 hf) t0 (mem_ball_self hr)).1.continuousAt

private lemma isLocalMaxGtAdd (coboundedInProof : NormedAddCommGroupNormedSpace_5) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : BallAnalyticAtCondition S ψ) {G : ℂ → ℝ} {z : ℂ} (hz : z ∉ S) (hG : AnalyticAt ℝ G z)
    (fderivInProof_20 : 0 < relativeInequalityAtDet G z) {ε : ℝ} (hε : 0 < ε) : ¬ IsLocalMax (fun w => ψ w + ε * G w) z := by
  intro coboundedInProof_2
  obtain ⟨r, hr, 𝓕, -, hbound, hHbound_13⟩ := hloc z hz
  obtain ⟨f, hf, hfz⟩ := hHbound_13 z (mem_ball_self hr)
  obtain ⟨hAnalyticOnNhdEqHdiff, hHboundMemBallSelf, -⟩ := hbound f hf z (mem_ball_self hr)
  have hIsLocalMaxEqBy_2 : IsLocalMax (fun w => f w + ε * G w) z := by
    filter_upwards [coboundedInProof_2, ball_mem_nhds z hr] with w hw hwb
    have hfw := (hbound f hf w hwb).2.2
    have hw' : ψ w + ε * G w ≤ ψ z + ε * G z := hw
    show f w + ε * G w ≤ f z + ε * G z
    rw [hfz]
    linarith
  have hsum : AnalyticAt ℝ (fun w => f w + ε * G w) z := hAnalyticOnNhdEqHdiff.add (analyticAt_const.mul hG)
  have hneg := coboundedInProof.1 (fun w => f w + ε * G w) z hsum hIsLocalMaxEqBy_2
  rw [coboundedInProof.2.1 f G ε z hAnalyticOnNhdEqHdiff hG] at hneg
  nlinarith [mul_pos hε fderivInProof_20]

private lemma analyticAtStrictBound (coboundedInProof : NormedAddCommGroupNormedSpace_5) {S : Finset ℂ} {c z : ℂ} (hCoeffMemS : z ∉ S)
    (hzcImpl : z ≠ c) : AnalyticAt ℝ (smoothTransitionLog S c) z ∧ 0 < relativeInequalityAtDet (smoothTransitionLog S c) z := by
  obtain ⟨-, hlinImpl, differentiableOnEqExp⟩ := coboundedInProof
  have hsum : ∀ T : Finset ℂ, z ∉ T →
      AnalyticAt ℝ (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z ∧
        relativeInequalityAtDet (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨analyticAt_const, by simp [relativeInequalityAtDet]⟩
    | insert a T ha ih =>
      intro hz
      have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have hzT : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨hT, hCobounded⟩ := ih hzT
      obtain ⟨ha1Impl, ha2Impl, -, -⟩ := differentiableOnEqExp a z hza
      have hfunImpl : (fun w => ∑ b ∈ insert a T, Real.log ‖w - b‖) =
          fun w => Real.log ‖w - a‖ + 1 * ∑ b ∈ T, Real.log ‖w - b‖ := by
        funext w
        rw [Finset.sum_insert ha, one_mul]
      rw [hfunImpl]
      refine ⟨ha1Impl.add (analyticAt_const.mul hT), ?_⟩
      rw [hlinImpl _ _ _ _ ha1Impl hT, ha2Impl, hCobounded]
      ring
  obtain ⟨hS1, hS2⟩ := hsum S hCoeffMemS
  obtain ⟨hc1, hc2Impl, hi1, hi2Impl⟩ := differentiableOnEqExp c z hzcImpl
  have hmid : AnalyticAt ℝ (fun w => ∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) z := hS1.add (analyticAt_const.mul hc1)
  have hfunImpl : smoothTransitionLog S c = fun w => (∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) + 1 * (‖w - c‖ ^ 2)⁻¹ := by
    funext w
    simp only [smoothTransitionLog]
    ring
  rw [hfunImpl]
  refine ⟨hmid.add (analyticAt_const.mul hi1), ?_⟩
  rw [hlinImpl _ _ _ _ hmid hi1, hlinImpl _ _ _ _ hS1 hc1, hS2, hc2Impl]
  linarith

private lemma addLtM {S : Finset ℂ} {ψ : ℂ → ℝ} {c : ℂ} (hc : c ∉ S)
    (valuationWithZero_4 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) {a : ℂ} (ha : a ∈ S) : ∀ᶠ z in 𝓝[≠] a, ψ z + ε * smoothTransitionLog S c z < M := by
  classical
  set H : ℂ → ℝ := fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖ -
    ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹ with hH
  have hsplit : ∀ z, smoothTransitionLog S c z = Real.log ‖z - a‖ + H z := by
    intro z
    simp only [smoothTransitionLog, hH, ← Finset.add_sum_erase S (fun b => Real.log ‖z - b‖) ha]
    ring
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hnorm : ∀ b : ℂ, ContinuousAt (fun z : ℂ => ‖z - b‖) a := fun b =>
    (continuous_id.sub continuous_const).norm.continuousAt
  have hsum : ContinuousAt (fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖) a := by
    refine tendsto_finsetSum _ fun b hb => ?_
    exact (hnorm b).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
  have hnc : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac)
  have hContinuousAtIdentity_10 : ContinuousAt H a :=
    (hsum.sub (continuousAt_const.mul ((hnorm c).log hnc))).add
      (((hnorm c).pow 2).inv₀ (pow_ne_zero 2 hnc))
  have hB : ∀ᶠ z in 𝓝[≠] a, H z < H a + 1 :=
    nhdsWithin_le_nhds (hContinuousAtIdentity_10.eventually (Iio_mem_nhds (lt_add_one (H a))))
  have hψ := valuationWithZero_4 a ha (ε / 2) (half_pos hε)
  have differentiableOnEqExp : ∀ᶠ z in 𝓝[≠] a, Real.log ‖z - a‖ < 2 * (M - ε * (H a + 1)) / ε :=
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a)).eventually_lt_atBot _
  filter_upwards [hB, hψ, differentiableOnEqExp] with z hz1Impl hz2 hz3
  rw [hsplit]
  have h1 : ε * H z < ε * (H a + 1) := mul_lt_mul_of_pos_left hz1Impl hε
  have h2 : Real.log ‖z - a‖ * ε < 2 * (M - ε * (H a + 1)) := (lt_div_iff₀ hε).mp hz3
  nlinarith

private lemma addLtM_2 {S : Finset ℂ} {ψ : ℂ → ℝ} (c : ℂ)
    (hBornologyLeLog : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) : ∀ᶠ z in Bornology.cobounded ℂ, ψ z + ε * smoothTransitionLog S c z < M := by
  have hnorm := tendsto_norm_cobounded_atTop (E := ℂ)
  have differentiableOnEqExp : Tendsto (fun z : ℂ => Real.log ‖z‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp hnorm
  set C : ℝ := (2 * (S.card : ℝ) + 1) * Real.log 2 + 1 with hC
  filter_upwards [hBornologyLeLog (ε / 2) (half_pos hε),
    hnorm.eventually_ge_atTop (∑ a ∈ S, ‖a‖ + 2 * ‖c‖ + 2),
    differentiableOnEqExp.eventually_gt_atTop (2 * (ε * C - M) / ε)] with z hψ hR hL
  have hRangeEqSumNonneg : 0 ≤ ∑ a ∈ S, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have hLogIdentity_298 : Real.log (2 * ‖z‖) = Real.log 2 + Real.log ‖z‖ :=
    Real.log_mul two_ne_zero hz.ne'
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ (S.card : ℝ) * (Real.log 2 + Real.log ‖z‖) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : ‖a‖ ≤ ∑ b ∈ S, ‖b‖ :=
      Finset.single_le_sum (f := fun b => ‖b‖) (fun b _ => norm_nonneg b) ha
    have hlowImpl : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    have hupImpl : ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
    rw [← hLogIdentity_298]
    exact Real.log_le_log (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c])
  have hzcImpl : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
  have logInProof_162 : Real.log ‖z‖ - Real.log 2 ≤ Real.log ‖z - c‖ := by
    rw [← Real.log_div hz.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have hinv : (‖z - c‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
  have hMulLeMulOfNonnegLeftIdentity_15 := mul_le_mul_of_nonneg_left logInProof_162 hcard
  have finrankInProof_23 : smoothTransitionLog S c z ≤ -Real.log ‖z‖ + C := by
    unfold smoothTransitionLog
    rw [hC]
    nlinarith
  have hL' : 2 * (ε * C - M) < Real.log ‖z‖ * ε := (div_lt_iff₀ hε).1 hL
  nlinarith [mul_le_mul_of_nonneg_left finrankInProof_23 hε.le]

private lemma normEqAdd_2 (coboundedInProof : NormedAddCommGroupNormedSpace_5) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : BallAnalyticAtCondition S ψ)
    (valuationWithZero_4 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (hBornologyLeLog : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {c : ℂ} (hc : c ∉ S) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) {t : ℂ} (ht : t ∉ S)
    (htc : r ≤ ‖t - c‖) :
    ∃ z, ‖z - c‖ = r ∧ ψ t + ε * smoothTransitionLog S c t ≤ ψ z + ε * smoothTransitionLog S c z := by
  classical
  set Φ : ℂ → ℝ := fun w => ψ w + ε * smoothTransitionLog S c w
  set M := Φ t
  have hδ : ∀ a, ∃ δ > 0, a ∈ S → ∀ z, z ≠ a → ‖z - a‖ < δ → Φ z < M := by
    intro a
    by_cases ha : a ∈ S
    · have h := addLtM hc valuationWithZero_4 hε M ha
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, h⟩ := h
      refine ⟨δ, hδ, fun _ z hza hz => h ?_ hza⟩
      rwa [dist_eq_norm]
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ hValuationEqZeroLtIff hδ using hδ
  obtain ⟨intermediateFieldFrame, -, hR0Impl⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (addLtM_2 c hBornologyLeLog hε M)
  have hfarImpl : ∀ z, M ≤ Φ z → ‖z‖ ≤ intermediateFieldFrame := by
    intro z hz
    by_contra h
    refine (hR0Impl ?_).not_ge hz
    simpa [mem_closedBall, dist_zero_right] using h
  have valuationAlgebraMap_5 : ∀ z, M ≤ Φ z → ∀ a ∈ S, z ≠ a → δ a ≤ ‖z - a‖ := by
    intro z hz a ha hza
    by_contra h
    exact (hδ a ha z hza (not_le.1 h)).not_ge hz
  set K : Set ℂ := closedBall (0 : ℂ) (intermediateFieldFrame + 1) ∩ {z | r ≤ ‖z - c‖} ∩
    ⋂ a ∈ S, {z | δ a / 2 ≤ ‖z - a‖} with hK
  have hAlgebraMapMemSubfield : ∀ z, z ∈ K ↔ ‖z‖ ≤ intermediateFieldFrame + 1 ∧ r ≤ ‖z - c‖ ∧ ∀ a ∈ S, δ a / 2 ≤ ‖z - a‖ := by
    intro z
    simp only [hK, Set.mem_inter_iff, Set.mem_iInter₂, mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, and_assoc]
  have derivationInProof_134 : ∀ z ∈ K, z ∉ S ∧ z ≠ c := by
    intro z hz
    obtain ⟨-, hzcImpl, hza⟩ := (hAlgebraMapMemSubfield z).1 hz
    refine ⟨fun hCoeffMemS => ?_, fun hZModEqSpan => ?_⟩
    · have h := hza z hCoeffMemS
      rw [sub_self, norm_zero] at h
      linarith [hValuationEqZeroLtIff z]
    · rw [hZModEqSpan, sub_self, norm_zero] at hzcImpl
      linarith
  have htKImpl : t ∈ K := by
    refine (hAlgebraMapMemSubfield t).2 ⟨by linarith [hfarImpl t le_rfl], htc, fun a ha => ?_⟩
    have h := valuationAlgebraMap_5 t le_rfl a ha (fun h => ht (h ▸ ha))
    linarith [hValuationEqZeroLtIff a]
  have hIsCompactIdentity_4 : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (intermediateFieldFrame + 1)).of_isClosed_subset ?_
      (fun z hz => hz.1.1)
    exact (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn Φ K := by
    intro z hz
    obtain ⟨hCoeffMemS, hzcImpl⟩ := derivationInProof_134 z hz
    exact ((continuousAtInProof_10 hloc hCoeffMemS).add (continuousAt_const.mul
      (analyticAtStrictBound coboundedInProof hCoeffMemS hzcImpl).1.continuousAt)).continuousWithinAt
  obtain ⟨z, hAdjoinMembership_2, hExistsIsMaxOnNonemptyClosedBall⟩ := hIsCompactIdentity_4.exists_isMaxOn ⟨t, htKImpl⟩ hcont
  have cardInProof_128 : M ≤ Φ z := isMaxOn_iff.1 hExistsIsMaxOnNonemptyClosedBall t htKImpl
  obtain ⟨hCoeffMemS, hzcImpl⟩ := derivationInProof_134 z hAdjoinMembership_2
  obtain ⟨-, hDistLeE, -⟩ := (hAlgebraMapMemSubfield z).1 hAdjoinMembership_2
  refine ⟨z, ?_, cardInProof_128⟩
  rcases hDistLeE.eq_or_lt with h | h
  · exact h.symm
  exfalso
  set V : Set ℂ := ball (0 : ℂ) (intermediateFieldFrame + 1) ∩ {w | r < ‖w - c‖} ∩
    ⋂ a ∈ S, {w | δ a / 2 < ‖w - a‖} with hV
  have hVopen : IsOpen V :=
    (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop))
  have hzV : z ∈ V := by
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    refine ⟨⟨by linarith [hfarImpl z cardInProof_128], h⟩, fun a ha => ?_⟩
    have h' := valuationAlgebraMap_5 z cardInProof_128 a ha (fun hza => hCoeffMemS (hza ▸ ha))
    linarith [hValuationEqZeroLtIff a]
  have hVK : V ⊆ K := by
    intro w hw
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right,
      Set.mem_ofPred_eq] at hw
    exact (hAlgebraMapMemSubfield w).2 ⟨hw.1.1.le, hw.1.2.le, fun a ha => (hw.2 a ha).le⟩
  have hLogGt : IsLocalMax Φ z :=
    hExistsIsMaxOnNonemptyClosedBall.isLocalMax (Filter.mem_of_superset (hVopen.mem_nhds hzV) hVK)
  have hG := analyticAtStrictBound coboundedInProof hCoeffMemS hzcImpl
  exact isLocalMaxGtAdd coboundedInProof hloc hCoeffMemS hG.1 hG.2 hε hLogGt

private lemma cardBound_248 {S : Finset ℂ} {c z : ℂ} {r : ℝ} (hz : ‖z - c‖ = r) :
    smoothTransitionLog S c z ≤ ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ := by
  unfold smoothTransitionLog
  rw [hz]
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ ∑ a ∈ S, (r + ‖c - a‖) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc Real.log ‖z - a‖ ≤ ‖z - a‖ := Real.log_le_self (norm_nonneg _)
      _ ≤ ‖z - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub z c a
      _ = r + ‖c - a‖ := by rw [hz]
  linarith

private lemma hdistNormPosIffLe (coboundedInProof : NormedAddCommGroupNormedSpace_5) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : BallAnalyticAtCondition S ψ)
    (valuationWithZero_4 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (hBornologyLeLog : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {t c : ℂ} (ht : t ∉ S) (hc : c ∉ S) : ψ t ≤ ψ c := by
  by_cases htc : t = c
  · rw [htc]
  have hdist : 0 < ‖t - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htc)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨tendstoGtAtTop, hr0, hball⟩ :=
    Metric.continuousAt_iff.mp (continuousAtInProof_10 hloc hc) (η / 2) (by positivity)
  obtain ⟨r, aevalCoeff_6⟩ : ∃ r, r = min (tendstoGtAtTop / 2) (‖t - c‖ / 2) := ⟨_, rfl⟩
  have hr : 0 < r := aevalCoeff_6 ▸ lt_min (by positivity) (by positivity)
  have hrtImpl : r ≤ ‖t - c‖ := aevalCoeff_6 ▸ (min_le_right _ _).trans (by linarith)
  have hValueNonneg_54 : r < tendstoGtAtTop := aevalCoeff_6 ▸ (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨D, discrInProof_5⟩ : ∃ D, D = |B - smoothTransitionLog S c t| + 1 := ⟨_, rfl⟩
  have hD : 0 < D := discrInProof_5 ▸ by positivity
  have hε : 0 < η / (2 * D) := by positivity
  obtain ⟨z, hz, hle⟩ := normEqAdd_2 coboundedInProof hloc valuationWithZero_4 hBornologyLeLog hc hr hε ht hrtImpl
  have hDivNeZeroDistinct_2 : ψ z < ψ c + η / 2 := by
    have h := hball (x := z) (by rw [dist_eq_norm, hz]; exact hValueNonneg_54)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hwz : η / (2 * D) * smoothTransitionLog S c z ≤ η / (2 * D) * B :=
    mul_le_mul_of_nonneg_left (hB ▸ cardBound_248 hz) hε.le
  have key : η / (2 * D) * (B - smoothTransitionLog S c t) ≤ η / 2 := by
    calc η / (2 * D) * (B - smoothTransitionLog S c t) ≤ η / (2 * D) * D := by
          gcongr
          linarith [le_abs_self (B - smoothTransitionLog S c t)]
      _ = η / 2 := by field_simp
  nlinarith [hle, hwz, key, hDivNeZeroDistinct_2]

theorem htLeAntisymm : DifferentiableOnMapsToCondition_2 := by
  intro coboundedInProof S ψ hloc valuationWithZero_4 hBornologyLeLog t ht t' ht'
  exact le_antisymm (hdistNormPosIffLe coboundedInProof hloc valuationWithZero_4 hBornologyLeLog ht ht')
    (hdistNormPosIffLe coboundedInProof hloc valuationWithZero_4 hBornologyLeLog ht' ht)

end SiegelModularVarieties.SequenceOfBlowupsCondition
