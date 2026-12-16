module

public import P.ArtinLFunctions.ExplicitFormula.CexpTopology
public import P.ArtinLFunctions.ExplicitFormula.IntegralLeEVariationOn

@[expose] public section

namespace ArtinLSeries.EVariationOnBoundedVariationOnTheory

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem cexpLeAdd {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hm : Measurable F)
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) (a1 a2 : ℝ) :
    ∃ C : ℝ, ∀ a t : ℝ, a1 ≤ a → a ≤ a2 → ‖cexpInProof_6 T F (a + t * I)‖ ≤ C / (1 + |t|) := by
  set V := (eVariationOn F (Set.Icc 0 T)).toReal with hV
  set LieSubmoduleSubmoduleCondition_2 := |F 0| + V with uIccOfLe_2
  set A := |a1| + |a2| with hA
  set E := Real.exp (A * T) with hBallIdentity_2
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have conjInProof_2 : 0 ≤ LieSubmoduleSubmoduleCondition_2 := by positivity
  have hE : 0 < E := Real.exp_pos _
  have hbdImpl : ∀ x ∈ Set.Icc 0 T, |F x| ≤ LieSubmoduleSubmoduleCondition_2 := by
    intro x hx
    have e := eVariationOn.edist_le F hx (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [edist_dist] at e
    have e' : dist (F x) (F 0) ≤ V := (ENNReal.ofReal_le_iff_le_toReal hbv).1 e
    rw [Real.dist_eq] at e'
    have := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith
  have hexpImpl : ∀ a, a1 ≤ a → a ≤ a2 → ∀ u ∈ Set.Icc 0 T, Real.exp (a * u) ≤ E := by
    intro a ha1Impl ha2Impl u hu
    refine Real.exp_le_exp.2 ?_
    have haAImpl : |a| ≤ A := by
      rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        linarith [le_abs_self a2, neg_abs_le a1, abs_nonneg a1, abs_nonneg a2]
    have h1 : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu.1
    have h2 : |a| * u ≤ A * T := mul_le_mul haAImpl hu.2 hu.1 (by positivity)
    linarith
  set K1 := LieSubmoduleSubmoduleCondition_2 * E + E * V + E * (LieSubmoduleSubmoduleCondition_2 * E) with uIccOfLe
  have hK1 : 0 ≤ K1 := by positivity
  set C0 := LieSubmoduleSubmoduleCondition_2 * E * T with uIccOfLe_3
  have hC0Impl : 0 ≤ C0 := by positivity
  set t0 := 1 + Real.pi / T with ht0Impl
  refine ⟨max (C0 * (1 + t0)) (2 * (Real.pi * K1)), fun a t ha1Impl ha2Impl => ?_⟩
  set pairIdentity : ℝ → ℂ := fun u => (F u : ℂ) * cexp ((a + t * I) * u) with rEqZero
  have hL : cexpInProof_6 T F (a + t * I) = ∫ u in (0 : ℝ)..T, pairIdentity u := rfl
  have hnorm : ∀ x v : ℝ, ‖(x : ℂ) * cexp ((a + t * I) * v)‖ = |x| * Real.exp (a * v) := by
    intro x v
    simp [Complex.norm_exp]
  have hb0Impl : ∀ u ∈ Set.Icc 0 T, ‖pairIdentity u‖ ≤ LieSubmoduleSubmoduleCondition_2 * E := fun u hu => by
    rw [rEqZero, hnorm]
    exact mul_le_mul (hbdImpl u hu) (hexpImpl a ha1Impl ha2Impl u hu) (Real.exp_pos _).le conjInProof_2
  have hpos : 0 < 1 + |t| := by positivity
  rw [hL]
  by_cases ht : |t| ≤ t0
  · have h1 : ‖∫ u in (0 : ℝ)..T, pairIdentity u‖ ≤ LieSubmoduleSubmoduleCondition_2 * E * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hT.le] at hu
        exact hb0Impl u (Set.Ioc_subset_Icc_self hu)
    rw [sub_zero, abs_of_pos hT] at h1
    calc ‖∫ u in (0 : ℝ)..T, pairIdentity u‖ ≤ C0 := h1
      _ ≤ C0 * (1 + t0) / (1 + |t|) := by
        rw [le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (by linarith) hC0Impl
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_left _ _
  · push_neg at ht
    have ht1Impl : 1 < |t| := by
      have : 0 < Real.pi / T := div_pos Real.pi_pos hT
      linarith
    have htposImpl : 0 < |t| := by linarith
    obtain ⟨h, isLocalInProof⟩ : ∃ h : ℝ, h = Real.pi / |t| := ⟨_, rfl⟩
    have hh : 0 < h := by rw [isLocalInProof]; exact div_pos Real.pi_pos htposImpl
    have hhT : h ≤ T := by
      rw [isLocalInProof, div_le_iff₀ htposImpl]
      have : Real.pi / T < |t| := by linarith
      rw [div_lt_iff₀ hT] at this
      linarith
    have intermediateFieldAdjoin_53 : t * h = Real.pi ∨ t * h = -Real.pi := by
      rcases le_or_gt 0 t with h0 | h0
      · left
        have h0Impl : 0 < t := by rwa [abs_of_nonneg h0] at htposImpl
        rw [isLocalInProof, abs_of_pos h0Impl, mul_div_assoc', div_eq_iff h0Impl.ne']
        ring
      · right
        rw [isLocalInProof, abs_of_neg h0, mul_div_assoc', div_eq_iff (by linarith)]
        ring
    have hm1 : cexp (-((t : ℂ) * (h : ℂ)) * I) = -1 := by
      have hc : (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) := by push_cast; ring
      rcases intermediateFieldAdjoin_53 with e | e <;> rw [hc, e] <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    set c : ℂ := cexp ((a : ℂ) * (h : ℂ)) with hCEqAdd
    have hcrImpl : c = ((Real.exp (a * h) : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
    have key : ∀ v : ℝ, pairIdentity v + c * pairIdentity (v - h) = ((F v : ℂ) - F (v - h)) * cexp ((a + t * I) * v) := by
      intro v
      have e : c * cexp ((a + t * I) * ((v - h : ℝ) : ℂ)) = -cexp ((a + t * I) * v) := by
        rw [hCEqAdd, ← Complex.exp_add,
          show (a : ℂ) * h + (a + t * I) * ((v - h : ℝ) : ℂ) = (a + t * I) * v + (-((t : ℂ) * h) * I) by
            push_cast; ring, Complex.exp_add, hm1, mul_neg_one]
      simp only [rEqZero]
      linear_combination (F (v - h) : ℂ) * e
    have hAEStronglyMeasurableEqBy_3 : AEStronglyMeasurable pairIdentity volume := by
      rw [rEqZero]
      fun_prop
    have expSymElim : IntervalIntegrable pairIdentity volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact Measure.integrableOn_of_bounded (M := LieSubmoduleSubmoduleCondition_2 * E) measure_Icc_lt_top.ne hAEStronglyMeasurableEqBy_3
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hb0Impl))
    have SubDegCondition : IntervalIntegrable (fun v => pairIdentity (v - h)) volume h (T + h) := by
      have := expSymElim.comp_sub_right h
      rwa [zero_add] at this
    have hIntervalIntegrableEqMonoSet_2 : IntervalIntegrable pairIdentity volume 0 h := expSymElim.mono_set (by
      rw [Set.uIcc_of_le hh.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl hhT)
    have hIntervalIntegrableEqMonoSet : IntervalIntegrable pairIdentity volume h T := expSymElim.mono_set (by
      rw [Set.uIcc_of_le hhT, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hh.le le_rfl)
    have CountableValuationConditionCondition : IntervalIntegrable (fun v => pairIdentity (v - h)) volume h T := SubDegCondition.mono_set (by
      rw [Set.uIcc_of_le hhT, Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have CountableCondition_3 : IntervalIntegrable (fun v => pairIdentity (v - h)) volume T (T + h) := SubDegCondition.mono_set (by
      rw [Set.uIcc_of_le (by linarith : T ≤ T + h), Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc hhT le_rfl)
    have e1 := intervalIntegral.integral_add_adjacent_intervals hIntervalIntegrableEqMonoSet_2 hIntervalIntegrableEqMonoSet
    have e2 := intervalIntegral.integral_add_adjacent_intervals CountableValuationConditionCondition CountableCondition_3
    have hshift : ∫ v in h..(T + h), pairIdentity (v - h) = ∫ u in (0 : ℝ)..T, pairIdentity u := by
      simp only [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right]
    have e3Impl : ∫ v in h..T, (pairIdentity v + c * pairIdentity (v - h)) =
        (∫ v in h..T, pairIdentity v) + c * ∫ v in h..T, pairIdentity (v - h) := by
      rw [intervalIntegral.integral_add hIntervalIntegrableEqMonoSet (CountableValuationConditionCondition.const_mul c), intervalIntegral.integral_const_mul]
    have hidImpl : (1 + c) * ∫ u in (0 : ℝ)..T, pairIdentity u = (∫ u in (0 : ℝ)..h, pairIdentity u) +
        (∫ v in h..T, (pairIdentity v + c * pairIdentity (v - h))) + c * ∫ v in T..(T + h), pairIdentity (v - h) := by
      linear_combination (-1 : ℂ) * e1 - e3Impl - c * e2 - c * hshift
    have matrixInProof_86 : ‖∫ u in (0 : ℝ)..h, pairIdentity u‖ ≤ LieSubmoduleSubmoduleCondition_2 * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := LieSubmoduleSubmoduleCondition_2 * E)
        (f := pairIdentity) fun u hu => by
          rw [Set.uIoc_of_le hh.le] at hu
          exact hb0Impl u ⟨hu.1.le, hu.2.trans hhT⟩
      rwa [sub_zero, abs_of_pos hh] at this
    have matrixOfApply : ‖∫ v in T..(T + h), pairIdentity (v - h)‖ ≤ LieSubmoduleSubmoduleCondition_2 * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h) (C := LieSubmoduleSubmoduleCondition_2 * E)
        (f := fun v => pairIdentity (v - h)) fun u hu => by
          rw [Set.uIoc_of_le (by linarith : T ≤ T + h)] at hu
          exact hb0Impl (u - h) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel_left, abs_of_pos hh] at this
    have subringInProof_21 : IntervalIntegrable (fun v => |F v - F (v - h)| * E) volume h T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hhT]
      refine Measure.integrableOn_of_bounded (M := 2 * LieSubmoduleSubmoduleCondition_2 * E) measure_Icc_lt_top.ne
        (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_))
      intro v hvImpl
      have b1Impl := abs_le.1 (hbdImpl v ⟨by linarith [hvImpl.1], hvImpl.2⟩)
      have b2Impl := abs_le.1 (hbdImpl (v - h) ⟨by linarith [hvImpl.1], by linarith [hvImpl.2]⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : |F v - F (v - h)| ≤ 2 * LieSubmoduleSubmoduleCondition_2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    have bM : ‖∫ v in h..T, (pairIdentity v + c * pairIdentity (v - h))‖ ≤ E * (h * V) := by
      calc ‖∫ v in h..T, (pairIdentity v + c * pairIdentity (v - h))‖ ≤ ∫ v in h..T, ‖pairIdentity v + c * pairIdentity (v - h)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hhT
        _ ≤ ∫ v in h..T, |F v - F (v - h)| * E := by
            refine intervalIntegral.integral_mono_on hhT (hIntervalIntegrableEqMonoSet.add (CountableValuationConditionCondition.const_mul c)).norm subringInProof_21 ?_
            intro v hvImpl
            rw [key, show ((F v : ℂ) - F (v - h)) = ((F v - F (v - h) : ℝ) : ℂ) by push_cast; ring,
              hnorm]
            exact mul_le_mul_of_nonneg_left (hexpImpl a ha1Impl ha2Impl v ⟨by linarith [hvImpl.1], hvImpl.2⟩)
              (abs_nonneg _)
        _ = (∫ v in h..T, |F v - F (v - h)|) * E := intervalIntegral.integral_mul_const _ _
        _ ≤ (h * V) * E := by
            gcongr
            exact ArtinLSeries.LocallyBoundedVariationOnAbsSubLeTheory.integralLeEVariationOn hh hhT hm hbv
        _ = E * (h * V) := by ring
    have hcnImpl : ‖c‖ ≤ E := by
      rw [hcrImpl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hexpImpl a ha1Impl ha2Impl h ⟨hh.le, hhT⟩
    have lamInProof_88 : 1 ≤ ‖1 + c‖ := by
      rw [hcrImpl, show (1 : ℂ) + ((Real.exp (a * h) : ℝ) : ℂ) = ((1 + Real.exp (a * h) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.exp_pos (a * h)]
    have hmainImpl : ‖∫ u in (0 : ℝ)..T, pairIdentity u‖ ≤ h * K1 := by
      have hS := mul_le_mul hcnImpl matrixOfApply (norm_nonneg _) hE.le
      calc ‖∫ u in (0 : ℝ)..T, pairIdentity u‖ ≤ ‖1 + c‖ * ‖∫ u in (0 : ℝ)..T, pairIdentity u‖ :=
            le_mul_of_one_le_left (norm_nonneg _) lamInProof_88
        _ = ‖(1 + c) * ∫ u in (0 : ℝ)..T, pairIdentity u‖ := (norm_mul _ _).symm
        _ ≤ ‖∫ u in (0 : ℝ)..h, pairIdentity u‖ + ‖∫ v in h..T, (pairIdentity v + c * pairIdentity (v - h))‖ +
              ‖c‖ * ‖∫ v in T..(T + h), pairIdentity (v - h)‖ := by
            rw [hidImpl, ← norm_mul]
            exact norm_add₃_le
        _ ≤ LieSubmoduleSubmoduleCondition_2 * E * h + E * (h * V) + E * (LieSubmoduleSubmoduleCondition_2 * E * h) := by gcongr
        _ = h * K1 := by rw [uIccOfLe]; ring
    have hK : 0 ≤ Real.pi * K1 := mul_nonneg Real.pi_pos.le hK1
    calc ‖∫ u in (0 : ℝ)..T, pairIdentity u‖ ≤ h * K1 := hmainImpl
      _ ≤ 2 * (Real.pi * K1) / (1 + |t|) := by
        rw [isLocalInProof, div_mul_eq_mul_div, div_le_div_iff₀ htposImpl hpos]
        nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ |t| - 1)]
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_right _ _

end ArtinLSeries.EVariationOnBoundedVariationOnTheory
