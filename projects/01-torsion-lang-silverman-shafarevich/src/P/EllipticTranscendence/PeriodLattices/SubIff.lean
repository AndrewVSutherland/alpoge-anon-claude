import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.AnalyticAt
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P

open Filter Topology

noncomputable section

namespace ExistsEventuallyEqPowSmulNonzeroTheory

theorem valueNeZero_199 (u : ℂ) : eeImpl u ≠ 0 := Complex.exp_ne_zero _

theorem singleIdentity_9 (a b : ℂ) : eeImpl (a + b) = eeImpl a * eeImpl b := by
  unfold eeImpl
  rw [mul_add, Complex.exp_add]

theorem mulEqPow_83 (n : ℕ) (u : ℂ) : eeImpl ((n : ℂ) * u) = eeImpl u ^ n := by
  unfold eeImpl
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem existsHballMetric {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∃ ContainsSpecialLinearPtsCondition : ℝ, ∀ u : ℂ, ContainsSpecialLinearPtsCondition ≤ u.im → P (eeImpl u) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun u hu => hball ?_⟩
  rw [dist_zero_right, normEqExp]
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : -Real.log ε / (2 * Real.pi) < u.im := by linarith
  rw [div_lt_iff₀ hpos] at h1
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

theorem existsEventuallyNhdsWithinIff {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ ContainsSpecialLinearPtsCondition : ℝ, ∀ u : ℂ, ContainsSpecialLinearPtsCondition ≤ u.im → P (eeImpl u) := by
  obtain ⟨ContainsSpecialLinearPtsCondition, hY⟩ := existsHballMetric (eventually_nhdsWithin_iff.mp hP)
  exact ⟨ContainsSpecialLinearPtsCondition, fun u hu => hY u hu (valueNeZero_199 u)⟩

theorem tendstoGtPow_3 (N : ℕ) (hN : N ≠ 0) :
    Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (tendstoGtPow N hN).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero N hs

theorem analyticAtIdentity_10 (a b : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (complexInProof_10 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b z = 0) :
    (∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), a s / b s = y s) ∨
      ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ a s / b s = (y s)⁻¹ := by
  obtain ⟨q, ub, hubImpl, hRightNeZeroOfMulDistinct_2, hbq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr complexInProof_10
  have hContinuousAtDistinct : ∀ᶠ s in 𝓝 (0 : ℂ), ub s ≠ 0 := hubImpl.continuousAt.eventually_ne hRightNeZeroOfMulDistinct_2
  by_cases hHouseEqBy : ∀ᶠ z in 𝓝 (0 : ℂ), a z = 0
  · left
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hHouseEqBy] with s hs
    rw [hs, zero_div]
  obtain ⟨p, arithmeticActionDistBound, hua, hExistsEventuallyEqPowSmulNonzero, hap⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hHouseEqBy
  have hAnalyticAtEqAnalyticAtWeierstrass : ∀ᶠ s in 𝓝 (0 : ℂ), arithmeticActionDistBound s ≠ 0 := hua.continuousAt.eventually_ne hExistsEventuallyEqPowSmulNonzero
  rcases le_or_gt q p with hqp | hpq
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    refine ⟨fun s => s ^ d * arithmeticActionDistBound s / ub s, ((analyticAt_id.pow d).mul hua).div hubImpl hRightNeZeroOfMulDistinct_2, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds hContinuousAtDistinct,
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    have h4Impl : s ≠ 0 := h4
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul, pow_add]
    field_simp
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    refine ⟨fun s => s ^ (d + 1) * ub s / arithmeticActionDistBound s, ((analyticAt_id.pow (d + 1)).mul hubImpl).div hua
      hExistsEventuallyEqPowSmulNonzero, by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds hContinuousAtDistinct,
      nhdsWithin_le_nhds hAnalyticAtEqAnalyticAtWeierstrass, self_mem_nhdsWithin] with s h1 h2 h3 h3Impl h4
    have h4Impl : s ≠ 0 := h4
    refine ⟨by simp [h4Impl, h3, h3Impl], ?_⟩
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul]
    rw [show p + d + 1 = p + (d + 1) by ring, pow_add]
    field_simp

theorem hasStrictFDerivAtIdentity (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ≠ 0) :
    ∃ toOverBaseChange : ℂ → ℂ, AnalyticAt ℂ toOverBaseChange 0 ∧ ∀ᶠ s in 𝓝 0, eeImpl (toOverBaseChange s) = w s := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun s => (Complex.log (w 0) + Complex.log (w s / w 0)) / (2 * Real.pi * Complex.I),
    ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const h2
    apply analyticAt_const.add
    apply AnalyticAt.clog (hw.div analyticAt_const hw0)
    show w 0 / w 0 ∈ Complex.slitPlane
    rw [div_self hw0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    unfold eeImpl
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.log (w 0) + Complex.log (w s / w 0)) /
        (2 * Real.pi * Complex.I)) = Complex.log (w 0) + Complex.log (w s / w 0) by
      field_simp]
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero hs hw0)]
    field_simp

theorem isOpenInProof_4 : IsOpen HsInProof := isOpen_lt continuous_const Complex.continuous_im

theorem isPreconnectedInProof_3 : IsPreconnected HsInProof := by
  have h := (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have e : {w : ℂ | (0 : ℝ) < Complex.imLm w} = HsInProof := by
    ext w
    simp [HsInProof]
  rwa [e] at h

theorem mulEqY_3 (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp

theorem powEqAdd_21 (hJ1 : LamAlgebraicNumbersCondition) (hJ2 : NumberFieldIsCMCondition) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s = y s) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : idealMvPowerSeries), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ ContainsSpecialLinearPtsCondition : ℝ,
      ∀ u : ℂ, ContainsSpecialLinearPtsCondition ≤ u.im → L (eeImpl u ^ ((e * m : ℕ+) : ℕ)) = upperHalfPlaneOfComplex ((e' : ℂ) * u + instMulIdentityCard φ (eeImpl u)) := by
  obtain ⟨mvPowerSeriesConstantCoeff_5, inlInProof_57⟩ := hJ2 (y 0)
  set z0 : ℂ := (mvPowerSeriesConstantCoeff_5 : ℂ) with pNat_11
  have hz0Impl : z0 ∈ HsInProof := by
    show 0 < (mvPowerSeriesConstantCoeff_5 : ℂ).im
    simpa using mvPowerSeriesConstantCoeff_5.im_pos
  have hAn : AnalyticOnNhd ℂ upperHalfPlaneOfComplex HsInProof := hJ1.1.1.analyticOnNhd isOpenInProof_4
  have hPNat_2 : upperHalfPlaneOfComplex z0 = y 0 := by rw [pNat_11, unfoldUpperHalfPlaneEq, inlInProof_57]
  have hH : AnalyticAt ℂ (fun t => upperHalfPlaneOfComplex (z0 + t) - y 0) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => z0 + t) 0 := by fun_prop
    exact ((hAn z0 hz0Impl).comp_of_eq h1 (by simp)).sub analyticAt_const
  have hH0 : upperHalfPlaneOfComplex (z0 + 0) - y 0 = 0 := by rw [add_zero, hPNat_2, sub_self]
  have hNeInProof : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), upperHalfPlaneOfComplex (z0 + t) - y 0 = 0 := by
    intro hz
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      have h1 := ((continuous_sub_right z0).tendsto z0)
      rwa [sub_self] at h1
    have logHeightLeFinrank : upperHalfPlaneOfComplex =ᶠ[𝓝 z0] fun _ => y 0 := by
      filter_upwards [hT.eventually hz] with w hw
      rw [show z0 + (w - z0) = w by ring, sub_eq_zero] at hw
      exact hw
    have hEqImpl := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnectedInProof_3
      hz0Impl logHeightLeFinrank
    obtain ⟨ContainsSpecialLinearPtsCondition, C, hY⟩ := hJ1.2.2.2.2.2
    set eisensteinSeriesUpperHalfPlane : ℝ := max (max ContainsSpecialLinearPtsCondition 1) ((C + Real.log ‖y 0‖ + 1) / (2 * Real.pi)) with hyv
    have hpos : 0 < 2 * Real.pi := by positivity
    have h1 : ContainsSpecialLinearPtsCondition ≤ eisensteinSeriesUpperHalfPlane := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ eisensteinSeriesUpperHalfPlane := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (C + Real.log ‖y 0‖ + 1) / (2 * Real.pi) ≤ eisensteinSeriesUpperHalfPlane := le_max_right _ _
    rw [div_le_iff₀ hpos] at h3
    have hmem : ((eisensteinSeriesUpperHalfPlane : ℂ) * Complex.I) ∈ HsInProof := by
      show 0 < ((eisensteinSeriesUpperHalfPlane : ℂ) * Complex.I).im
      rw [mulEqY_3]
      linarith
    have hb := (hY ((eisensteinSeriesUpperHalfPlane : ℂ) * Complex.I) (by rw [mulEqY_3]; exact h1)).2
    rw [hEqImpl hmem, mulEqY_3] at hb
    linarith
  obtain ⟨m0, ψ, hψ, finsuppSingle_54, hcomp⟩ := analyticAtEqPow (fun t => upperHalfPlaneOfComplex (z0 + t) - y 0) (fun s => y s - y 0)
    hH (hy.sub analyticAt_const) hH0 (sub_self _) hNeInProof
  refine ⟨m0, fun m => ?_⟩
  have hφ : AnalyticAt ℂ (fun s => z0 + ψ (s ^ (m : ℕ))) 0 :=
    analyticAt_const.add (analyticAtGtPow_4 ψ hψ m (PNat.ne_zero m))
  refine ⟨0, analyticAtInProof_5 _ hφ, Or.inr ?_, ?_⟩
  · rw [analyticAtIdentity_7]
    show 0 < (z0 + ψ ((0 : ℂ) ^ (m : ℕ))).im
    rw [zero_pow (PNat.ne_zero m), finsuppSingle_54, add_zero]
    exact hz0Impl
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s ^ ((m0 * m : ℕ+) : ℕ)) = upperHalfPlaneOfComplex (instMulIdentityCard (analyticAtInProof_5 _ hφ) s) := by
    filter_upwards [(tendstoGtPow_3 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (germCoeEqEq _ hφ),
      nhdsWithin_le_nhds ((tendstoGtPow (m : ℕ) (PNat.ne_zero m)).eventually hcomp)]
      with s h1 h2 h3
    rw [h1, h2]
    simp only [sub_left_inj] at h3
    rw [h3, ← pow_mul, hN]
  obtain ⟨ContainsSpecialLinearPtsCondition, hY0Impl⟩ := existsEventuallyNhdsWithinIff hP
  refine ⟨ContainsSpecialLinearPtsCondition, fun u hu => ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact hY0Impl u hu

theorem powEqAdd_37 (hJ1 : LamAlgebraicNumbersCondition) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ L s = (y s)⁻¹) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : idealMvPowerSeries), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ ContainsSpecialLinearPtsCondition : ℝ,
      ∀ u : ℂ, ContainsSpecialLinearPtsCondition ≤ u.im → L (eeImpl u ^ ((e * m : ℕ+) : ℕ)) = upperHalfPlaneOfComplex ((e' : ℂ) * u + instMulIdentityCard φ (eeImpl u)) := by
  have hAnalyticAtIdentity_22 : AnalyticAt ℂ haveILimUnder 0 := hJ1.2.2.2.1
  have hI0 : haveILimUnder 0 = 0 := hJ1.2.2.2.2.1
  obtain ⟨ContainsSpecialLinearPtsCondition, C, hY⟩ := hJ1.2.2.2.2.2
  have hNeInProof : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), haveILimUnder z = 0 := by
    intro hz
    obtain ⟨hMap_4, hHahnSeriesIdentity⟩ := existsHballMetric hz
    have h1 : ContainsSpecialLinearPtsCondition ≤ ((max ContainsSpecialLinearPtsCondition hMap_4 : ℝ) * Complex.I : ℂ).im := by
      rw [mulEqY_3]; exact le_max_left _ _
    have h2 : hMap_4 ≤ ((max ContainsSpecialLinearPtsCondition hMap_4 : ℝ) * Complex.I : ℂ).im := by
      rw [mulEqY_3]; exact le_max_right _ _
    have h3 := (hY _ h1).1
    rw [hHahnSeriesIdentity _ h2, mul_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m0, ψ, hψ, finsuppSingle_54, hcomp⟩ := analyticAtEqPow haveILimUnder y hAnalyticAtIdentity_22 hy hI0 hy0 hNeInProof
  have hPNat : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro hz
    have hE : ∀ᶠ s in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hcomp,
        (tendstoGtPow_3 _ (PNat.ne_zero m0)).eventually hL] with s h1 h2 h3
      rw [h1, hI0] at h2
      exact h3.1 h2.symm
    obtain ⟨_, h⟩ := hE.exists
    exact h
  obtain ⟨k, w, hw, hw0, incInProof_3⟩ := hψ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hPNat
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 := incInProof_3.self_of_nhds
    rw [finsuppSingle_54, sub_zero, pow_zero, one_smul] at h1
    exact hw0 h1.symm
  obtain ⟨toOverBaseChange, hConstantCoeffEqZero, hee⟩ := hasStrictFDerivAtIdentity w hw hw0
  refine ⟨m0, fun m => ?_⟩
  have hm : (m : ℕ) ≠ 0 := PNat.ne_zero m
  have hφ : AnalyticAt ℂ (fun s => toOverBaseChange (s ^ (m : ℕ))) 0 := analyticAtGtPow_4 toOverBaseChange hConstantCoeffEqZero m hm
  refine ⟨k * m, analyticAtInProof_5 _ hφ, Or.inl (Nat.pos_of_ne_zero (mul_ne_zero hk hm)), ?_⟩
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  set B : ℝ := ‖toOverBaseChange 0‖ + 1 with hB
  have hbdImpl : ∀ᶠ t in 𝓝 (0 : ℂ), ‖toOverBaseChange t‖ < B :=
    hConstantCoeffEqZero.continuousAt.norm.tendsto.eventually_lt_const (by rw [hB]; linarith)
  have hTm := tendstoGtPow (m : ℕ) hm
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      instMulIdentityCard (analyticAtInProof_5 _ hφ) s = toOverBaseChange (s ^ (m : ℕ)) ∧
      ψ (s ^ (m : ℕ)) = (s ^ (m : ℕ) - 0) ^ k • w (s ^ (m : ℕ)) ∧
      eeImpl (toOverBaseChange (s ^ (m : ℕ))) = w (s ^ (m : ℕ)) ∧
      haveILimUnder (ψ (s ^ (m : ℕ))) = y ((s ^ (m : ℕ)) ^ (m0 : ℕ)) ∧
      L (s ^ ((m0 * m : ℕ+) : ℕ)) = (y (s ^ ((m0 * m : ℕ+) : ℕ)))⁻¹ ∧
      ‖toOverBaseChange (s ^ (m : ℕ))‖ < B := by
    filter_upwards [nhdsWithin_le_nhds (germCoeEqEq _ hφ), nhdsWithin_le_nhds (hTm.eventually incInProof_3),
      nhdsWithin_le_nhds (hTm.eventually hee), nhdsWithin_le_nhds (hTm.eventually hcomp),
      (tendstoGtPow_3 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (hTm.eventually hbdImpl)] with s h1 h2 h3 h4 h5 h6Impl
    exact ⟨h1, h2, h3, h4, h5.2, h6Impl⟩
  obtain ⟨hMap_4, hHahnSeriesIdentity⟩ := existsEventuallyNhdsWithinIff hP
  refine ⟨max (max hMap_4 0) (ContainsSpecialLinearPtsCondition + B), fun u hu => ?_⟩
  have hu1 : hMap_4 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu0 : 0 ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : ContainsSpecialLinearPtsCondition + B ≤ u.im := le_trans (le_max_right _ _) hu
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := hHahnSeriesIdentity u hu1
  set q := eeImpl u with hq
  set z : ℂ := ((k * m : ℕ) : ℂ) * u + instMulIdentityCard (analyticAtInProof_5 _ hφ) q with hz
  have hPowIdentity_565 : eeImpl z = ψ (q ^ (m : ℕ)) := by
    rw [hz, singleIdentity_9, mulEqPow_83, h1, h3, h2, ← hq, sub_zero, smul_eq_mul, ← pow_mul, mul_comm k]
  have hCongrDeriv : ContainsSpecialLinearPtsCondition ≤ z.im := by
    have e1 : z.im = ((k * m : ℕ) : ℝ) * u.im + (toOverBaseChange (q ^ (m : ℕ))).im := by
      rw [hz, h1, Complex.add_im, Complex.mul_im]
      simp
    have e2 : 1 ≤ ((k * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk hm)
    have e3Impl : u.im ≤ ((k * m : ℕ) : ℝ) * u.im := le_mul_of_one_le_left hu0 e2
    have e4 : -‖toOverBaseChange (q ^ (m : ℕ))‖ ≤ (toOverBaseChange (q ^ (m : ℕ))).im :=
      neg_le_of_abs_le (Complex.abs_im_le_norm _)
    rw [e1]
    linarith
  have hj := (hY z hCongrDeriv).1
  rw [hPowIdentity_565, h4, ← pow_mul, ← hN] at hj
  rw [h5]
  exact (eq_inv_of_mul_eq_one_left hj).symm

theorem haIdealBound (hJ1 : LamAlgebraicNumbersCondition) (hJ2 : NumberFieldIsCMCondition) : GermCondition_7 := by
  intro a b hb
  obtain ⟨a', ha', hfaImpl, -⟩ := idealBound_2 a
  obtain ⟨b', hb', hfb, -⟩ := idealBound_2 b
  have hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), instMulIdentityCard a s / instMulIdentityCard b s = a' s / b' s := by
    filter_upwards [nhdsWithin_le_nhds hfaImpl, nhdsWithin_le_nhds hfb] with s h1 h2
    rw [h1, h2]
  rcases analyticAtIdentity_10 a' b' ha' hb' (valueEqZero_739 b hb b' hfb) with
    ⟨y, hy, hr⟩ | ⟨y, hy, hy0, hr⟩
  · refine powEqAdd_21 hJ1 hJ2 (fun s => instMulIdentityCard a s / instMulIdentityCard b s) y hy ?_
    filter_upwards [hL, hr] with s h1 h2
    exact h1.trans h2
  · refine powEqAdd_37 hJ1 (fun s => instMulIdentityCard a s / instMulIdentityCard b s) y hy hy0 ?_
    filter_upwards [hL, hr] with s h1 h2
    exact ⟨h2.1, h1.trans h2.2⟩

end ExistsEventuallyEqPowSmulNonzeroTheory

theorem pNat_2 (hJ1 : LamAlgebraicNumbersCondition) (hJ2 : NumberFieldIsCMCondition) : GermCondition_7 := ExistsEventuallyEqPowSmulNonzeroTheory.haIdealBound hJ1 hJ2

theorem subIff_60 (hJ1 : LamAlgebraicNumbersCondition) (hJ2 : NumberFieldIsCMCondition) : subIff := ⟨hhIdealBound, pNat_2 hJ1 hJ2⟩

theorem pNat : GermCondition_7 := pNat_2 JInvariantUnlikelyIntersections.J.mulIdentityOfReal JInvariantUnlikelyIntersections.J.symOfApply

theorem subIff_36 : subIff := subIff_60 JInvariantUnlikelyIntersections.J.mulIdentityOfReal JInvariantUnlikelyIntersections.J.symOfApply

end

end JInvariantUnlikelyIntersections.P
