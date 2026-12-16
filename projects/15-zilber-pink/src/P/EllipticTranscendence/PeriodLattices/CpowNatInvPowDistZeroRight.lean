import Mathlib
import P.EllipticTranscendence.PeriodLattices.SMemEval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem powEqNorm_2 {t : ℂ} (ht : t ≠ 0) {M : ℕ} (hM : M ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (htc : ‖t‖ < c ^ M) : ∃ s : ℂ, s ^ M = t ∧ s ≠ 0 ∧ ‖s‖ < c := by
  refine ⟨t ^ ((M : ℂ)⁻¹), Complex.cpow_nat_inv_pow t hM, ?_, ?_⟩
  · intro h
    apply ht
    rw [← Complex.cpow_nat_inv_pow t hM, h, zero_pow hM]
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ hc h M
    rw [← norm_pow, Complex.cpow_nat_inv_pow t hM] at h2
    linarith

theorem hitImpl {realInProof_37 : ℝ} (hρ : 0 < realInProof_37) {M : ℕ} (hM : M ≠ 0) (Y : ℝ) {t : ℂ} (ht : t ≠ 0)
    (htc : ‖t‖ < (realInProof_37 * Real.exp (-2 * Real.pi * Y)) ^ M) :
    ∃ u : ℂ, ((realInProof_37 : ℂ) * eeImpl u) ^ M = t ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ Y < u.im := by
  obtain ⟨s, hs, hs0, hscImpl⟩ := powEqNorm_2 ht hM (by positivity) htc
  have continuousInProof_99 : (realInProof_37 : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hq : s / realInProof_37 ≠ 0 := div_ne_zero hs0 continuousInProof_99
  obtain ⟨u, hu, hCoeffIdentity_11, hAbsReLeNormIdentity_2, himImpl⟩ := logIdentity_84 hq
  refine ⟨u, ?_, hCoeffIdentity_11, hAbsReLeNormIdentity_2, ?_⟩
  · rw [hu, mul_div_cancel₀ _ continuousInProof_99, hs]
  · rw [himImpl]
    have h1 : ‖s / realInProof_37‖ < Real.exp (-2 * Real.pi * Y) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]
      exact hscImpl
    have h2 : Real.log ‖s / realInProof_37‖ < -2 * Real.pi * Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

theorem normBoundInProof_229 {realInProof_37 : ℝ} (h0 : 0 < realInProof_37) (h1 : realInProof_37 ≤ 1) {M : ℕ} (hM : M ≠ 0) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖((realInProof_37 : ℂ) * q) ^ M‖ ≤ realInProof_37 := by
  have hn : ‖(realInProof_37 : ℂ) * q‖ ≤ realInProof_37 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc realInProof_37 * ‖q‖ ≤ realInProof_37 * 1 := mul_le_mul_of_nonneg_left hq h0.le
      _ = realInProof_37 := mul_one _
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hn.trans h1) hM).trans hn

theorem analyticAtGtAdd_2 {z0 : ℂ} (hz0Impl : z0 ∈ HsInProof) : AnalyticAt ℂ (fun t => upperHalfPlaneOfComplex (z0 + t)) 0 := by
  have h : AnalyticAt ℂ upperHalfPlaneOfComplex (z0 + 0) := by
    rw [add_zero]
    exact JInvariantUnlikelyIntersections.J.mulIdentityOfReal.1.1.analyticAt (JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2.mem_nhds hz0Impl)
  exact h.comp (analyticAt_const.add analyticAt_id)

theorem ballInclusionInProof {z0 : ℂ} {r : ℝ} (hr : r ≤ z0.im) : ball z0 r ⊆ HsInProof := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w - z0)
  rw [Complex.sub_im] at h
  show 0 < w.im
  linarith [neg_abs_le (w.im - z0.im)]

theorem addGt_131 {z0 : ℂ} (hz0Impl : z0 ∈ HsInProof) :
    PolynomialEvalCondition (ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 (fun t => upperHalfPlaneOfComplex (z0 + t)) (analyticAtGtAdd_2 hz0Impl)) 1 := by
  intro p hp logHeightLeFinrank
  have hfA := ExistsEventuallyEqPowSmulNonzeroTheory.germCoeEqEq (fun t => upperHalfPlaneOfComplex (z0 + t)) (analyticAtGtAdd_2 hz0Impl)
  have hf1 : instMulIdentityCard (1 : idealMvPowerSeries) =ᶠ[𝓝 0] 1 := germCoeEqEq_2 _ _ rfl
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (upperHalfPlaneOfComplex (z0 + t)) = 0 := by
    filter_upwards [logHeightLeFinrank, hfA, hf1] with t h1 h2 h3
    have h2' : instMulIdentityCard (ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 (fun t => upperHalfPlaneOfComplex (z0 + t)) (analyticAtGtAdd_2 hz0Impl)) t =
      upperHalfPlaneOfComplex (z0 + t) := h2
    have h3Impl : instMulIdentityCard (1 : idealMvPowerSeries) t = 1 := h3
    rw [h2', h3Impl] at h1
    simpa using h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h2
  have hr : 0 < min ε z0.im := lt_min hε hz0Impl
  refine infiniteInProof_2 JInvariantUnlikelyIntersections.J.mulIdentityOfReal isOpen_ball (ballInclusionInProof (min_le_right _ _))
    ⟨z0, mem_ball_self hr⟩ ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h := hb (show dist (w - z0) 0 < ε by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  rw [add_sub_cancel] at h
  exact h

theorem algebraMapEqW_2 (w : ℂ) : algebraMapInProof_7 1 w = w := by simp [algebraMapInProof_7]

theorem addGtPNat (cpowNatInvPow : DiscriminantCondition_2) : NumberFieldCondition_12 := by
  classical
  intro n V i hi z0 hz0Impl
  have hJ1 := JInvariantUnlikelyIntersections.J.mulIdentityOfReal
  set A := ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 (fun t => upperHalfPlaneOfComplex (z0 + t)) (analyticAtGtAdd_2 hz0Impl) with hAEqAdd
  obtain ⟨M, realInProof_133, -, polynomialPadicAlgCl_2⟩ := sMemEval cpowNatInvPow V i hi A 1 (addGt_131 hz0Impl)
  have hM0Impl : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hfA := ExistsEventuallyEqPowSmulNonzeroTheory.germCoeEqEq (fun t => upperHalfPlaneOfComplex (z0 + t)) (analyticAtGtAdd_2 hz0Impl)
  have hf1 : instMulIdentityCard (1 : idealMvPowerSeries) =ᶠ[𝓝 0] 1 := germCoeEqEq_2 _ _ rfl
  obtain ⟨hMulLeftCancelIdentity, hSubMemPow, hb1⟩ := Metric.eventually_nhds_iff.mp (hfA.and hf1)
  obtain ⟨hMap_6, -, hOneIdentity_12⟩ := expStrictBound_3 (lt_min one_pos (half_pos hz0Impl))
  set y1Impl := max realInProof_133 hMap_6 with maxInProof_127
  set realInProof_37 := Real.exp (-2 * Real.pi * y1Impl) with expInProof_164
  have algebraMapInProof_148 : realInProof_37 < min 1 (z0.im / 2) := hOneIdentity_12 y1Impl (le_max_right _ _)
  have kInProof : 0 < realInProof_37 := Real.exp_pos _
  have hLtOfLtOfLeIdentity_39 : realInProof_37 ≤ 1 := (lt_of_lt_of_le algebraMapInProof_148 (min_le_left _ _)).le
  have hLtOfLtOfLeIdentity_20 : realInProof_37 < z0.im / 2 := lt_of_lt_of_le algebraMapInProof_148 (min_le_right _ _)
  set complexInProof_19 : ℂ → ℂ := fun q => z0 + ((realInProof_37 : ℂ) * q) ^ (M : ℕ) with cpowNatInvPow_2
  have hHasDerivAtEqDifferentiableAt : DifferentiableOn ℂ complexInProof_19 (ball 0 1) :=
    ((differentiable_const _).add (((differentiable_const _).mul differentiable_id).pow _)).differentiableOn
  have hsmImpl : ∀ q ∈ ball (0 : ℂ) 1, ‖((realInProof_37 : ℂ) * q) ^ (M : ℕ)‖ ≤ realInProof_37 := fun q hq =>
    normBoundInProof_229 kInProof hLtOfLtOfLeIdentity_39 hM0Impl (by rw [mem_ball, dist_zero_right] at hq; exact hq.le)
  obtain ⟨intermediateFieldPowerSeries, hLeMaxLeft_2, hLeMaxLeft⟩ := polynomialPadicAlgCl_2 y1Impl (le_max_left _ _) 0 complexInProof_19 hHasDerivAtEqDifferentiableAt
    ⟨‖z0‖ + 1, fun q hq => (norm_add_le _ _).trans (by linarith [hsmImpl q hq])⟩
    ⟨z0.im / 2, half_pos hz0Impl, fun q hq => by
      have h1 := Complex.abs_im_le_norm (((realInProof_37 : ℂ) * q) ^ (M : ℕ))
      have h2 := neg_abs_le (((realInProof_37 : ℂ) * q) ^ (M : ℕ)).im
      simp only [cpowNatInvPow_2, Complex.add_im]
      linarith [hsmImpl q hq]⟩
  obtain ⟨PosDefCondition, hTendstoIdentity_2⟩ := existsMvPolynomialEval hJ1 intermediateFieldPowerSeries V.G
  set univFilter_12 := max PosDefCondition 1 with univFilterMax
  set ρ := min hMulLeftCancelIdentity ((realInProof_37 * Real.exp (-2 * Real.pi * univFilter_12)) ^ (M : ℕ)) with hMaxSqrtEqMax
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := lt_min hSubMemPow (by positivity)
  have hExpEqMinLeRight : ρ ≤ (realInProof_37 * Real.exp (-2 * Real.pi * univFilter_12)) ^ (M : ℕ) := min_le_right _ _
  have hTrueIdentity : ∀ β ∈ intermediateFieldPowerSeries, ∀ u : ℂ, β.β u i = z0 + ((realInProof_37 : ℂ) * eeImpl u) ^ (M : ℕ) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := hLeMaxLeft_2 β hβ
    simp [cardCharZero.β, he, hφ, cpowNatInvPow_2]
  have hhit : ∀ β ∈ intermediateFieldPowerSeries, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ HsInProof, β.β u i = w := by
    intro β hβ w hw0 hw
    obtain ⟨u, hu, -, -, himImpl⟩ := hitImpl kInProof hM0Impl univFilter_12 (norm_pos_iff.mp hw0) (lt_of_lt_of_le hw hExpEqMinLeRight)
    refine ⟨u, show 0 < u.im by linarith [le_max_right PosDefCondition 1], ?_⟩
    rw [hTrueIdentity β hβ u, hu]
    ring
  have hoverImpl : ∀ β ∈ intermediateFieldPowerSeries, ∀ u : ℂ, univFilter_12 ≤ u.im → ballInProof (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine overInProof_4 V β i (fun k hk => ?_) ?_ (hTendstoIdentity_2 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := hLeMaxLeft_2 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [cardCharZero.β, he, hw]⟩
    · let U : Set ℂ := ball z0 ρ ∩ {z0}ᶜ
      have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
      have hSphereMembership_3 : U ⊆ HsInProof := fun w hw => ballInclusionInProof (r := ρ) (by
        have h1 : (realInProof_37 * Real.exp (-2 * Real.pi * univFilter_12)) ^ (M : ℕ) ≤ realInProof_37 * Real.exp (-2 * Real.pi * univFilter_12) :=
          pow_le_of_le_one (by positivity) (by
            have : Real.exp (-2 * Real.pi * univFilter_12) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [Real.pi_pos, le_max_right PosDefCondition 1]
            nlinarith) hM0Impl
        have h2 : realInProof_37 * Real.exp (-2 * Real.pi * univFilter_12) ≤ realInProof_37 := by
          have : Real.exp (-2 * Real.pi * univFilter_12) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.pi_pos, le_max_right PosDefCondition 1]
          nlinarith
        linarith) hw.1
      have hUne : U.Nonempty := by
        refine ⟨z0 + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos hDominantModulusEqLtOfLeOfNe)]
          linarith
        · intro h
          have h' : ((ρ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x => x - z0) (Set.mem_singleton_iff.mp h)
            simpa using this
          have : ρ / 2 = 0 := by exact_mod_cast h'
          linarith
      refine (infiniteInProof_2 hJ1 hUo hSphereMembership_3 hUne).mono (Set.image_mono ?_)
      intro w hw
      have hw1 : ‖w - z0‖ < ρ := by rw [← dist_eq_norm]; exact hw.1
      have hw0 : 0 < ‖w - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      obtain ⟨u, hu, hLatticeEqBy⟩ := hhit β hβ w hw0 hw1
      exact ⟨u, hu, hLatticeEqBy⟩
  refine ⟨ρ, hDominantModulusEqLtOfLeOfNe, ↑(intermediateFieldPowerSeries.filter (fun β => Over β V)), Finset.finite_toSet _,
    fun β hβ => (Finset.mem_filter.mp hβ).2, ?_, fun β hβ => hhit β (Finset.mem_filter.mp hβ).1⟩
  intro z hz hV hInvEqZeroDistinct hzi
  obtain ⟨u, hu, hCoeffIdentity_11, hAbsReLeNormIdentity_2, himImpl⟩ :=
    hitImpl kInProof hM0Impl univFilter_12 (norm_pos_iff.mp hInvEqZeroDistinct) (lt_of_lt_of_le hzi hExpEqMinLeRight)
  have hSpecEqFromSpec : u ∈ R := ⟨hCoeffIdentity_11, hAbsReLeNormIdentity_2, by linarith [le_max_right PosDefCondition 1]⟩
  have hu0 : 0 < u.im := by linarith [le_max_right PosDefCondition 1]
  have hq : eeImpl (u + Complex.I * y1Impl) ^ (M : ℕ) = z i - z0 := by rw [addEqExp_10, ← expInProof_164, hu]
  have ht : dist (z i - z0) 0 < hMulLeftCancelIdentity := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzi (min_le_left _ _)
  obtain ⟨hA1, hB1⟩ := hb1 ht
  have hA1' : instMulIdentityCard A (z i - z0) = upperHalfPlaneOfComplex (z0 + (z i - z0)) := hA1
  have hB1' : instMulIdentityCard (1 : idealMvPowerSeries) (z i - z0) = 1 := hB1
  obtain ⟨β, hβ, hg⟩ := hLeMaxLeft z hz hV u hu0 (by rw [hq, hB1']; exact one_ne_zero)
    (by rw [hq, hA1', hB1', div_one, add_sub_cancel])
  choose g hg' using hg
  let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then 1 else g k h
  have aevalIdentityEqHeight : z = arithmeticActionImpl γ (β.β u) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [arithmeticActionImpl, γ, dif_pos rfl, algebraMapEqW_2]
      rw [hTrueIdentity β hβ u, hu]
      ring
    · simp only [arithmeticActionImpl, γ, dif_neg hk]
      exact hg' k hk
  have hByIdentity_49 : ballInProof (β.β u) ∈ V.V := by
    rw [← arithmeticActionIdentity_47 hJ1 γ (fun k => ltOfLtOfLeMem β hu0 k), ← aevalIdentityEqHeight]
    exact hV
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, hoverImpl β hβ u himImpl.le hByIdentity_49⟩, u, hSpecEqFromSpec, γ, by simp [γ], aevalIdentityEqHeight⟩

end

end JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory
