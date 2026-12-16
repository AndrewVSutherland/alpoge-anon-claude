import Mathlib
import P.EllipticTranscendence.PeriodLattices.CpowNatInvPowDistZeroRight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem subIdentity_321 (x : ℂ) (k : ℤ) : eeImpl (x - k) = eeImpl x := by
  unfold eeImpl
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x - k) =
      2 * Real.pi * Complex.I * x + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem algebraMapEqAdd_6 (k : ℤ) {w : ℂ} (hw : w ∈ HsInProof) : algebraMapInProof_7 (ModularGroup.T ^ k) w = w + k := by
  have h := algebraMapEqUpperHalfPlane (ModularGroup.T ^ k) ⟨w, hw⟩
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  exact h

theorem addEqW_3 (M : ℕ+) (y1Impl : ℝ) (w : ℂ) (a : ℝ) (ha : a * M = w.re) :
    (M : ℂ) * (((a : ℝ) : ℂ) + Complex.I * ((w.im / M - y1Impl : ℝ) : ℂ)) +
      Complex.I * ((M : ℂ) * y1Impl) = w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero M
  apply Complex.ext
  · simp
    linarith [mul_comm a (M : ℝ)]
  · simp
    field_simp
    ring

theorem metricEventuallyNhdsIff : PolynomialEvalCondition 1 (ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 haveILimUnder JInvariantUnlikelyIntersections.J.mulIdentityOfReal.2.2.2.1) := by
  intro p hp logHeightLeFinrank
  have hJ1 := JInvariantUnlikelyIntersections.J.mulIdentityOfReal
  obtain ⟨ContainsSpecialLinearPtsCondition, C, hY0Impl⟩ := hJ1.2.2.2.2.2
  have hfB := ExistsEventuallyEqPowSmulNonzeroTheory.germCoeEqEq haveILimUnder hJ1.2.2.2.1
  have hf1 : instMulIdentityCard (1 : idealMvPowerSeries) =ᶠ[𝓝 0] 1 := germCoeEqEq_2 _ _ rfl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (logHeightLeFinrank.and (hfB.and hf1))
  obtain ⟨hNormBound_10, hNormBound_8, hPowEqBy_91⟩ := normBoundInProof_22 hε
  set Y' := max (max hNormBound_10 ContainsSpecialLinearPtsCondition) 0 with hY'
  have oneLeExpExp : ∀ z : ℂ, Y' < z.im → p.eval (upperHalfPlaneOfComplex z) = 0 := by
    intro z hz
    have h1 : hNormBound_10 ≤ z.im := by linarith [le_max_left hNormBound_10 ContainsSpecialLinearPtsCondition, le_max_left (max hNormBound_10 ContainsSpecialLinearPtsCondition) 0]
    have h2 : ContainsSpecialLinearPtsCondition ≤ z.im := by linarith [le_max_right hNormBound_10 ContainsSpecialLinearPtsCondition, le_max_left (max hNormBound_10 ContainsSpecialLinearPtsCondition) 0]
    obtain ⟨hn, hB, h1Impl⟩ := hb (show dist (eeImpl z) 0 < ε by rw [dist_zero_right]; exact hPowEqBy_91 z h1)
    have hB' : instMulIdentityCard (ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 haveILimUnder hJ1.2.2.2.1) (eeImpl z) = haveILimUnder (eeImpl z) := hB
    have hSubMembershipEqNNReal : instMulIdentityCard (1 : idealMvPowerSeries) (eeImpl z) = 1 := h1Impl
    have hj := (hY0Impl z h2).1
    have hNeInProof : haveILimUnder (eeImpl z) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    have hn2 : ¬(instMulIdentityCard (ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 haveILimUnder hJ1.2.2.2.1) (eeImpl z) ≠ 0 ∧
        p.eval (instMulIdentityCard (1 : idealMvPowerSeries) (eeImpl z) / instMulIdentityCard (ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 haveILimUnder hJ1.2.2.2.1) (eeImpl z)) ≠ 0) := hn
    rw [hB', hSubMembershipEqNNReal] at hn2
    have hvalImpl : 1 / haveILimUnder (eeImpl z) = upperHalfPlaneOfComplex z := by
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_left hj).symm
    rw [hvalImpl] at hn2
    by_contra hc
    exact hn2 ⟨hNeInProof, hc⟩
  have hUo : IsOpen {z : ℂ | Y' < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hSphereMembership_3 : {z : ℂ | Y' < z.im} ⊆ HsInProof := fun z hz => by
    show 0 < z.im
    have : (0 : ℝ) ≤ Y' := le_max_right _ _
    exact lt_of_le_of_lt this hz
  have hUne : ({z : ℂ | Y' < z.im}).Nonempty := ⟨Complex.I * ((Y' + 1 : ℝ) : ℂ), by simp⟩
  refine infiniteInProof_2 hJ1 hUo hSphereMembership_3 hUne ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact oneLeExpExp z hz

theorem pNatNeZero (cpowNatInvPow : DiscriminantCondition_2) : NumberFieldIndepConditionCondition_2 := by
  classical
  intro n V i hi
  have hJ1 := JInvariantUnlikelyIntersections.J.mulIdentityOfReal
  obtain ⟨ContainsSpecialLinearPtsCondition, C, hY0Impl⟩ := hJ1.2.2.2.2.2
  set mvPolynomialInProof_1023 := ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 haveILimUnder hJ1.2.2.2.1 with analyticAtInProof_79
  obtain ⟨M, realInProof_133, -, polynomialPadicAlgCl_2⟩ := sMemEval cpowNatInvPow V i hi 1 mvPolynomialInProof_1023 metricEventuallyNhdsIff
  have hM0Impl : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hMr : (0 : ℝ) < M := by exact_mod_cast PNat.pos M
  have hfB := ExistsEventuallyEqPowSmulNonzeroTheory.germCoeEqEq haveILimUnder hJ1.2.2.2.1
  have hf1 : instMulIdentityCard (1 : idealMvPowerSeries) =ᶠ[𝓝 0] 1 := germCoeEqEq_2 _ _ rfl
  obtain ⟨hMulLeftCancelIdentity, hSubMemPow, hb1⟩ := Metric.eventually_nhds_iff.mp (hfB.and hf1)
  obtain ⟨hNormBound_10, -, hPowEqBy_91⟩ := normBoundInProof_22 hSubMemPow
  set y1Impl := max realInProof_133 1 with maxInProof_127
  have hLeMaxRightIdentity_20 : 1 ≤ y1Impl := le_max_right _ _
  set complexInProof_19 : ℂ → ℂ := fun _ => Complex.I * ((M : ℂ) * y1Impl) with cpowNatInvPow_2
  have hMulIdentity_430 : ∀ q, (complexInProof_19 q).im = M * y1Impl := fun q => by simp [cpowNatInvPow_2]
  obtain ⟨intermediateFieldPowerSeries, hLeMaxLeft_2, hLeMaxLeft⟩ := polynomialPadicAlgCl_2 y1Impl (le_max_left _ _) M complexInProof_19 (differentiableOn_const _)
    ⟨‖Complex.I * ((M : ℂ) * y1Impl)‖, fun _ _ => le_rfl⟩
    ⟨M * y1Impl, by positivity, fun q _ => (hMulIdentity_430 q).ge⟩
  obtain ⟨PosDefCondition, hTendstoIdentity_2⟩ := existsMvPolynomialEval hJ1 intermediateFieldPowerSeries V.G
  set univFilter_12 := max PosDefCondition 1 with univFilterMax
  have hLeMaxRightIdentity_38 : 1 ≤ univFilter_12 := le_max_right _ _
  set Y := max (M * (univFilter_12 + y1Impl)) (max hNormBound_10 ContainsSpecialLinearPtsCondition) with hAlgebraMapEqAeval
  have hTrueIdentity : ∀ β ∈ intermediateFieldPowerSeries, ∀ u : ℂ, β.β u i = (M : ℂ) * u + Complex.I * ((M : ℂ) * y1Impl) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := hLeMaxLeft_2 β hβ
    simp [cardCharZero.β, he, hφ, cpowNatInvPow_2]
  have hhit : ∀ β ∈ intermediateFieldPowerSeries, ∀ w : ℂ, M * y1Impl < w.im → ∃ u ∈ HsInProof, β.β u i = w := by
    intro β hβ w hw
    refine ⟨((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - y1Impl : ℝ) : ℂ), ?_, ?_⟩
    · show 0 < (((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - y1Impl : ℝ) : ℂ)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [sub_pos, lt_div_iff₀ hMr]
      linarith
    · rw [hTrueIdentity β hβ]
      exact addEqW_3 M y1Impl w _ (by field_simp)
  have hoverImpl : ∀ β ∈ intermediateFieldPowerSeries, ∀ u : ℂ, univFilter_12 ≤ u.im → ballInProof (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine overInProof_4 V β i (fun k hk => ?_) ?_ (hTendstoIdentity_2 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := hLeMaxLeft_2 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [cardCharZero.β, he, hw]⟩
    · have hUo : IsOpen {w : ℂ | M * y1Impl < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hSphereMembership_3 : {w : ℂ | M * y1Impl < w.im} ⊆ HsInProof := fun w hw => by
        show 0 < w.im
        have : (0 : ℝ) ≤ M * y1Impl := by positivity
        exact lt_of_le_of_lt this hw
      have hUne : ({w : ℂ | M * y1Impl < w.im}).Nonempty :=
        ⟨Complex.I * ((M * y1Impl + 1 : ℝ) : ℂ), by simp⟩
      refine (infiniteInProof_2 hJ1 hUo hSphereMembership_3 hUne).mono (Set.image_mono ?_)
      intro w hw
      obtain ⟨u, hu, hLatticeEqBy⟩ := hhit β hβ w hw
      exact ⟨u, hu, hLatticeEqBy⟩
  have hYLeMax : M * (univFilter_12 + y1Impl) ≤ Y := le_max_left _ _
  refine ⟨Y, ↑(intermediateFieldPowerSeries.filter (fun β => Over β V)), Finset.finite_toSet _, fun β hβ => ?_, ?_,
    fun β hβ w hw => hhit β (Finset.mem_filter.mp hβ).1 w ?_⟩
  · obtain ⟨expInProof_153, hO⟩ := Finset.mem_filter.mp hβ
    refine ⟨hO, ?_⟩
    rw [(hLeMaxLeft_2 β expInProof_153).1]
    exact PNat.pos M
  · intro z hz hV hzi
    have hLeMaxRightIdentity_44 : ContainsSpecialLinearPtsCondition ≤ (z i).im := by linarith [le_max_right hNormBound_10 ContainsSpecialLinearPtsCondition, le_max_right (M * (univFilter_12 + y1Impl)) (max hNormBound_10 ContainsSpecialLinearPtsCondition)]
    have hLeMaxLeftIdentity_35 : hNormBound_10 ≤ (z i).im := by linarith [le_max_left hNormBound_10 ContainsSpecialLinearPtsCondition, le_max_right (M * (univFilter_12 + y1Impl)) (max hNormBound_10 ContainsSpecialLinearPtsCondition)]
    set x := (z i).re / M with hxdef
    set kkImpl : ℤ := ⌊x⌋ * ((M : ℕ) : ℤ) with pNat_6
    set u : ℂ := ((Int.fract x : ℝ) : ℂ) + Complex.I * (((z i).im / M - y1Impl : ℝ) : ℂ) with hudef
    have hfr : Int.fract x * M = (z i - kkImpl).re := by
      rw [Complex.sub_re, Complex.intCast_re, pNat_6]
      push_cast
      rw [← Int.self_sub_floor, hxdef]
      field_simp
    have hzu : (M : ℂ) * u + Complex.I * ((M : ℂ) * y1Impl) = z i - kkImpl := by
      have h := addEqW_3 M y1Impl (z i - kkImpl) (Int.fract x) hfr
      rw [Complex.sub_im, Complex.intCast_im, sub_zero] at h
      exact h
    have hHudefIdentity : u.im = (z i).im / M - y1Impl := by simp [hudef]
    have hInlIdentity_12 : univFilter_12 ≤ u.im := by
      rw [hHudefIdentity, le_sub_iff_add_le, le_div_iff₀ hMr]
      linarith
    have hu0 : 0 < u.im := by linarith
    have hSpecEqFromSpec : u ∈ R := ⟨by simp [hudef, Int.fract_nonneg], by
      have h := (Int.fract_lt_one x).le
      simpa [hudef] using h, by linarith⟩
    have hq : eeImpl (u + Complex.I * y1Impl) ^ (M : ℕ) = eeImpl (z i) := by
      rw [← subIdentity_321 (z i) kkImpl, ← hzu, ← add_zero ((M : ℂ) * u + _), show
        (M : ℂ) * u + Complex.I * ((M : ℂ) * y1Impl) + 0 = ((M : ℕ) : ℂ) * (u + Complex.I * y1Impl) + 0 by
          push_cast
          ring, addEqPow_15]
      simp [eeImpl]
    have ht : dist (eeImpl (z i)) 0 < hMulLeftCancelIdentity := by
      rw [dist_zero_right]
      exact hPowEqBy_91 _ hLeMaxLeftIdentity_35
    obtain ⟨hB1, h11Impl⟩ := hb1 ht
    have hB1' : instMulIdentityCard mvPolynomialInProof_1023 (eeImpl (z i)) = haveILimUnder (eeImpl (z i)) := hB1
    have hMulRightCancelIdentity : instMulIdentityCard (1 : idealMvPowerSeries) (eeImpl (z i)) = 1 := h11Impl
    have hj := (hY0Impl (z i) hLeMaxRightIdentity_44).1
    have hNeInProof : haveILimUnder (eeImpl (z i)) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    obtain ⟨β, hβ, hg⟩ := hLeMaxLeft z hz hV u hu0 (by rw [hq, hB1']; exact hNeInProof)
      (by rw [hq, hB1', hMulRightCancelIdentity, one_div]; exact eq_inv_of_mul_eq_one_left hj)
    choose g hg' using hg
    let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then ModularGroup.T ^ kkImpl else g k h
    have aevalIdentityEqHeight : z = arithmeticActionImpl γ (β.β u) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [arithmeticActionImpl, γ, dif_pos rfl]
        rw [algebraMapEqAdd_6 kkImpl (ltOfLtOfLeMem β hu0 _), hTrueIdentity β hβ u, hzu]
        ring
      · simp only [arithmeticActionImpl, γ, dif_neg hk]
        exact hg' k hk
    have hByIdentity_49 : ballInProof (β.β u) ∈ V.V := by
      rw [← arithmeticActionIdentity_47 hJ1 γ (fun k => ltOfLtOfLeMem β hu0 k), ← aevalIdentityEqHeight]
      exact hV
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ, hoverImpl β hβ u hInlIdentity_12 hByIdentity_49⟩, u, hSpecEqFromSpec, γ, ?_, aevalIdentityEqHeight⟩
    simp only [γ, dif_pos rfl]
    exact Subgroup.zpow_mem_zpowers _ _
  · have : (0 : ℝ) ≤ M * univFilter_12 := by positivity
    nlinarith

end

end JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory

namespace JInvariantUnlikelyIntersections.P

theorem idealCondition_21 (idealCondition : IdealCondition) : ModelSpecCondition :=
  ⟨DistZeroRightEventuallyNhdsIffTheory.addGtPNat idealCondition.2.2, DistZeroRightEventuallyNhdsIffTheory.pNatNeZero idealCondition.2.2⟩

end JInvariantUnlikelyIntersections.P
