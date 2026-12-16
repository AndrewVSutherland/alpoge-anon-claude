import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.MilnorWood.Order

private def fderivContinuousLinearMap_2 (w : ℂ → ℝ) (t : ℂ) : ℂ →L[ℝ] ℝ := (fderiv ℝ w t).comp (ContinuousLinearMap.mul ℝ ℂ (-I))

private theorem contDiffOnInProof_9 {U : Set ℂ} {w : ℂ → ℝ} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) :
    ContDiffOn ℝ 1 (fderivContinuousLinearMap_2 w) U :=
  (hw.fderiv_of_isOpen hU (by norm_num)).clm_comp contDiffOn_const

private theorem differentiableAtFderivEq {U : Set ℂ} {w : ℂ → ℝ} {t : ℂ} (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U)
    (ht : t ∈ U) : fderivInProof_7 (fderivContinuousLinearMap_2 w) t = relativeInequalityAtDet w t := by
  have hD : DifferentiableAt ℝ (fderiv ℝ w) t :=
    ((hw.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero t ht).differentiableAt
      (hU.mem_nhds ht)
  set Φ := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (ContinuousLinearMap.mul ℝ ℂ (-I))
  have e : fderivContinuousLinearMap_2 w = Φ ∘ fderiv ℝ w := rfl
  have hF : fderiv ℝ (fderivContinuousLinearMap_2 w) t = Φ.comp (fderiv ℝ (fderiv ℝ w) t) := by
    rw [e]
    exact (Φ.hasFDerivAt.comp t hD.hasFDerivAt).fderiv
  simp [fderivInProof_7, relativeInequalityAtDet, hF, Φ]

private theorem jumpIdentity_3 (w : ℂ → ℝ) :
    jumpInProof_2 (fun t => fderivContinuousLinearMap_2 w t) = jumpInProof_2 (fun t v => fderiv ℝ w t (-I * v)) := by
  congr 1

private theorem measurableSetMemBall (S : Finset ℂ) (r : Option ℂ → ℝ) :
    MeasurableSet (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
  measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)

private theorem ballMembership_10 {S : Finset ℂ} {r : Option ℂ → ℝ} (hr : ∀ β, 0 < r β) :
    ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht htsImpl =>
  ht.2 (mem_iUnion₂.2 ⟨t, htsImpl, mem_ball_self (hr _)⟩)

private theorem logBound_562 {S : Finset ℂ} {w : ℂ → ℝ} {a : ℂ → ℝ} {δ C : ℝ}
    (hw : ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C)
    {b : ℂ} (hb : b ∈ S) :
    ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, w (oInclusion (some b) r θ) ≤ 2 * a b * Real.log r + C' := by
  obtain ⟨ρ, realInProof_79, hρ⟩ : ∃ ρ : ℝ, (∀ b' ∈ S.erase b, ρ < ‖b' - b‖) ∧ 0 < ρ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b' ∈ S.erase b, ρ < ‖b' - b‖ := by
      refine (Filter.eventually_all_finset _).2 fun b' hb' => ?_
      have : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hb'))
      exact nhdsWithin_le_nhds (eventually_lt_nhds this)
    exact (h1.and self_mem_nhdsWithin).exists
  set g : ℂ → ℝ := fun t => ∑ b' ∈ S.erase b, a b' * Real.log (‖t - b'‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2)
  have hNeInProof : ∀ t ∈ closedBall b ρ, ∀ b' ∈ S.erase b, t - b' ≠ 0 := by
    intro t ht b' hb' h
    rw [sub_eq_zero] at h
    subst h
    have := realInProof_79 t hb'
    rw [mem_closedBall, dist_eq_norm] at ht
    linarith
  have hg : ContinuousOn g (closedBall b ρ) := by
    refine ContinuousOn.add (continuousOn_finsetSum _ fun b' hb' => ?_) ?_
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t ht => ?_)
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (hNeInProof t ht b' hb'))
    · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t _ => ?_)
      positivity
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall b ρ).exists_bound_of_continuousOn hg
  refine ⟨C₀ + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ
  obtain ⟨hr0, hRStrictBound_2⟩ := hr
  have hmonomial : oInclusion (some b) r θ = circleMap b r θ := rfl
  rw [hmonomial]
  set t := circleMap b r θ
  have htbImpl : ‖t - b‖ = r := by
    simp [t, circleMap_sub_center, abs_of_pos hr0]
  have htS : t ∉ S := by
    intro htS
    by_cases h : t = b
    · rw [h, sub_self, norm_zero] at htbImpl
      linarith
    · have := realInProof_79 t (Finset.mem_erase.2 ⟨h, htS⟩)
      linarith
  have h1 := hw t htS
  rw [← Finset.add_sum_erase S _ hb, htbImpl, Real.log_pow] at h1
  have h2 : g t ≤ C₀ := by
    have := hC₀ t (by rw [mem_closedBall, dist_eq_norm, htbImpl]; exact hRStrictBound_2.le)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  simp only [g] at h2
  push_cast at h1
  nlinarith [h1, h2]

private theorem logIdentity_230 {u c : ℂ} (hu : u ≠ 0) (hc : 1 - c * u ≠ 0) :
    Real.log (‖u⁻¹ - c‖ ^ 2) = Real.log (‖1 - c * u‖ ^ 2) - 2 * Real.log ‖u‖ := by
  have e : u⁻¹ - c = (1 - c * u) * u⁻¹ := by
    rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [e, norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hc))
    (pow_ne_zero _ (norm_ne_zero_iff.2 (inv_ne_zero hu))), norm_inv, inv_pow, Real.log_inv]
  simp only [Real.log_pow]
  push_cast; ring

private theorem logIdentity_158 {u : ℂ} (hu : u ≠ 0) :
    Real.log (1 + ‖u⁻¹‖ ^ 2) = Real.log (1 + ‖u‖ ^ 2) - 2 * Real.log ‖u‖ := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have e : 1 + ‖u⁻¹‖ ^ 2 = (1 + ‖u‖ ^ 2) * (‖u‖ ^ 2)⁻¹ := by
    rw [norm_inv]; field_simp; ring
  rw [e, Real.log_mul (by positivity) (inv_ne_zero (pow_ne_zero _ hn)), Real.log_inv, Real.log_pow]
  push_cast; ring

private theorem logBound_680 {S : Finset ℂ} {w : ℂ → ℝ} {a : ℂ → ℝ} {δ C : ℝ}
    (hw : ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C) :
    ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      w (oInclusion none r θ) ≤ 2 * -(δ + ∑ b ∈ S, a b) * Real.log r + C' := by
  set ρ : ℝ := 1 / (1 + ∑ b ∈ S, ‖b‖) with hMaxSqrtEqMax
  have hsum : 0 ≤ ∑ b ∈ S, ‖b‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hρ : 0 < ρ := by positivity
  have finsuppSingle_53 : ∀ b ∈ S, ∀ u : ℂ, ‖u‖ ≤ ρ → ‖b * u‖ < 1 := by
    intro b hb u hu
    have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun b => ‖b‖) (fun _ _ => norm_nonneg _) hb
    rw [norm_mul]
    calc ‖b‖ * ‖u‖ ≤ ‖b‖ * ρ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ < 1 := by
        rw [hMaxSqrtEqMax, mul_one_div, div_lt_one (by positivity)]; linarith
  have hNeInProof : ∀ b ∈ S, ∀ u : ℂ, ‖u‖ ≤ ρ → 1 - b * u ≠ 0 := by
    intro b hb u hu h0
    have h1 := finsuppSingle_53 b hb u hu
    have h2 : b * u = 1 := by linear_combination -h0
    rw [h2] at h1
    simp at h1
  set g : ℂ → ℝ := fun u => ∑ b ∈ S, a b * Real.log (‖1 - b * u‖ ^ 2) + δ * Real.log (1 + ‖u‖ ^ 2) with hg
  have hgcImpl : ContinuousOn g (closedBall 0 ρ) := by
    apply ContinuousOn.add
    · apply continuousOn_finsetSum
      intro b hb
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro u hu
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (hNeInProof b hb u (mem_closedBall_zero_iff.1 hu)))
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log (by fun_prop)
      intro u _; positivity
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hgcImpl
  refine ⟨C₀ + C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr θ
  set u := circleMap 0 r θ with hu
  have valueNeZero_14 : ‖u‖ = r := by simp [hu, abs_of_pos hr.1]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, valueNeZero_14]; exact hr.1.ne'
  have hAevalIdentity_109 : ‖u‖ ≤ ρ := valueNeZero_14 ▸ hr.2.le
  have hmonomial : oInclusion none r θ = u⁻¹ := rfl
  have htS : u⁻¹ ∉ S := by
    intro h
    apply hNeInProof _ h u hAevalIdentity_109
    rw [inv_mul_cancel₀ hu0, sub_self]
  have key := hw _ htS
  have hMatrix_2 : ∑ b ∈ S, a b * Real.log (‖u⁻¹ - b‖ ^ 2) =
      ∑ b ∈ S, a b * Real.log (‖1 - b * u‖ ^ 2) - (∑ b ∈ S, a b) * (2 * Real.log ‖u‖) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [logIdentity_230 hu0 (hNeInProof b hb u hAevalIdentity_109)]; ring
  rw [hmonomial]
  rw [hMatrix_2, logIdentity_158 hu0, valueNeZero_14] at key
  have hb := hC₀ u (mem_closedBall_zero_iff.2 hAevalIdentity_109)
  rw [Real.norm_eq_abs] at hb
  have hbound : g u ≤ C₀ := (le_abs_self _).trans hb
  simp only [hg] at hbound
  rw [valueNeZero_14] at hbound
  linarith

private theorem addLtNorm (S : Finset ℂ) : ∃ ρ > 0, ∀ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < ρ) →
    ∀ b ∈ S, ‖b‖ + r b < (r none)⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → r b + r b' < ‖b' - b‖ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b ∈ S, ‖b‖ + ρ < ρ⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → 2 * ρ < ‖b' - b‖ := by
    rw [Filter.eventually_all_finset]
    intro b _
    refine Eventually.and ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos, tendsto_inv_nhdsGT_zero.eventually_gt_atTop (‖b‖ + 1)]
        with ρ hρ hLamBound_4
      linarith [hρ.2]
    · rw [Filter.eventually_all_finset]
      intro b' _
      by_cases hbbImpl : b' = b
      · exact Eventually.of_forall fun _ h => absurd hbbImpl h
      · have hpos : 0 < ‖b' - b‖ / 2 := by
          have : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hbbImpl)
          positivity
        filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
        linarith [hρ.2]
  obtain ⟨ρ, hρ, hDominantModulusEqLtOfLeOfNe⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨ρ, hDominantModulusEqLtOfLeOfNe, fun r hr b hb => ⟨?_, fun b' hb' hNeInProof => ?_⟩⟩
  · have : ρ⁻¹ < (r none)⁻¹ := (inv_lt_inv₀ hDominantModulusEqLtOfLeOfNe (hr none).1).2 (hr none).2
    linarith [(hρ b hb).1, (hr b).2]
  · linarith [(hρ b hb).2 b' hb' hNeInProof, (hr b).2, (hr b').2]

private theorem integrableOnLeAdd (hG : ContDiffOnIntegrableOnCondition) (hE : ContDiffOnOInclusionCondition) {S : Finset ℂ} {w : ℂ → ℝ} {δ : ℝ}
    (h : ContDiffOnLogCondition_2 S w δ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < ρ) ∧
      IntegrableOn (relativeInequalityAtDet w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
      ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), relativeInequalityAtDet w t ≤ 4 * Real.pi * δ + ε := by
  obtain ⟨hw2Impl, -, a, C, hw⟩ := h
  have hS : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hw1 : ContDiffOn ℝ 1 w (↑S)ᶜ := hw2Impl.of_le (by norm_num)
  obtain ⟨ρ₀, hOneBound_25, hsep⟩ := addLtNorm S
  set ε' := ε / (S.card + 1) with hε'
  have hIooMemNhdsGT : 0 < ε' := by positivity
  have hSizeLePow : 0 < min ρ ρ₀ := lt_min hρ hOneBound_25
  set α : Option ℂ → ℝ := fun β => β.elim (-(δ + ∑ b ∈ S, a b)) a with hα
  have key : ∀ β : Option ℂ, ∃ s, 0 < s ∧ s < min ρ ρ₀ ∧
      (β ∈ S.insertNone → 4 * Real.pi * α β - ε' ≤ jumpInProof_2 (fun t => fderivContinuousLinearMap_2 w t) β s) := by
    intro β
    by_cases hβ : β ∈ S.insertNone
    · obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
          w (oInclusion β r θ) ≤ 2 * α β * Real.log r + C' := by
        cases β with
        | none => exact logBound_680 hw
        | some b => exact logBound_562 hw (by simpa using hβ)
      have hf := hE S w β (α β) C' ε' hw1 hIooMemNhdsGT hC'
      obtain ⟨s, hs, hsIImpl⟩ := (hf.and_eventually (Ioo_mem_nhdsGT hSizeLePow)).exists
      exact ⟨s, hsIImpl.1, hsIImpl.2, fun _ => by rw [jumpIdentity_3]; exact hs⟩
    · exact ⟨min ρ ρ₀ / 2, by positivity, by linarith, fun h => absurd h hβ⟩
  choose r hr0 hRStrictBound_2 hABound_2 using key
  have hsepImpl := hsep r fun β => ⟨hr0 β, (hRStrictBound_2 β).trans_le (min_le_right _ _)⟩
  obtain ⟨hint, heq⟩ := hG S (fderivContinuousLinearMap_2 w) r (contDiffOnInProof_9 hS hw2Impl) hr0 hsepImpl
  have hcongrImpl : EqOn (fderivInProof_7 (fderivContinuousLinearMap_2 w)) (relativeInequalityAtDet w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    fun t ht => differentiableAtFderivEq hS hw2Impl (ballMembership_10 hr0 ht)
  refine ⟨r, fun β => ⟨hr0 β, (hRStrictBound_2 β).trans_le (min_le_left _ _)⟩,
    hint.congr_fun hcongrImpl (measurableSetMemBall S r), ?_⟩
  rw [← setIntegral_congr_fun (measurableSetMemBall S r) hcongrImpl, heq]
  have hsum := Finset.sum_le_sum hABound_2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_insertNone, Finset.sum_insertNone] at hsum
  simp only [hα, Option.elim_none, Option.elim_some, Finset.sum_const, nsmul_eq_mul] at hsum
  have hε : (S.card : ℝ) * ε' + ε' = ε := by
    rw [hε']; field_simp
  linarith

theorem natDegreeInProof_4 : SubalgebraConditionCondition := by
  intro hG hE S w δ h
  have hmSImpl : MeasurableSet ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl.measurableSet
  have hnn : ∀ t ∈ (↑S : Set ℂ)ᶜ, 0 ≤ relativeInequalityAtDet w t := fun t ht => h.2.1 t ht
  have hmeas : Measurable (relativeInequalityAtDet w) := by
    have h1 : Continuous fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L 1 1 := by fun_prop
    have h2 : Continuous fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L I I := by fun_prop
    exact (h1.measurable.comp (measurable_fderiv ℝ (fderiv ℝ w))).add
      (h2.measurable.comp (measurable_fderiv ℝ (fderiv ℝ w)))
  have hδ : 0 ≤ 4 * Real.pi * δ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr, -, hle⟩ := integrableOnLeAdd hG hE h hε one_pos
    have : 0 ≤ ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), relativeInequalityAtDet w t :=
      setIntegral_nonneg (measurableSetMemBall S r)
        fun t ht => hnn t (ballMembership_10 (fun β => (hr β).1) ht)
    linarith
  have hseq : ∀ n : ℕ, ∃ r : Option ℂ → ℝ, (∀ β, 0 < r β ∧ r β < 1 / ((n : ℝ) + 1)) ∧
      IntegrableOn (relativeInequalityAtDet w) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
      ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), relativeInequalityAtDet w t ≤ 4 * Real.pi * δ + 1 / ((n : ℝ) + 1) :=
    fun n => integrableOnLeAdd hG hE h (by positivity) (by positivity)
  choose r hr hint hle using hseq
  set R : ℕ → Set ℂ := fun n => ball 0 (r n none)⁻¹ \ ⋃ b ∈ S, ball b (r n b) with hR
  set F : ℂ → ENNReal := fun t => ENNReal.ofReal (relativeInequalityAtDet w t) with hF
  have hsub : ∀ n, R n ⊆ (↑S)ᶜ := fun n => ballMembership_10 fun β => (hr n β).1
  have finsuppSingle_53 : ∀ c > 0, ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < c := fun c hc =>
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)
  have logHeightLeFinrank : ∀ t ∈ (↑S : Set ℂ)ᶜ, ∀ᶠ n in atTop, t ∈ R n := by
    intro t ht
    have hb : ∀ᶠ n in atTop, ∀ b ∈ S, r n (some b) < ‖t - b‖ := by
      rw [Filter.eventually_all_finset]
      intro b hb
      have : 0 < ‖t - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hb))
      filter_upwards [finsuppSingle_53 _ this] with n hn
      exact (hr n _).2.trans hn
    filter_upwards [hb, finsuppSingle_53 (1 / (‖t‖ + 1)) (by positivity)] with n hn hn'
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h0 := (hr n none).1
      have h1 : r n none < (‖t‖ + 1)⁻¹ := by simpa [one_div] using (hr n none).2.trans hn'
      have h2 : ‖t‖ + 1 < (r n none)⁻¹ := (lt_inv_comm₀ (by positivity) h0).2 h1
      linarith
    · simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
      exact fun b hb => (hn b hb).le
  have hENNRealIdentity_4 : ∫⁻ t in (↑S)ᶜ, F t ≤ ENNReal.ofReal (4 * Real.pi * δ) := by
    calc ∫⁻ t in (↑S)ᶜ, F t ≤ ∫⁻ t in (↑S)ᶜ, liminf (fun n => (R n).indicator F t) atTop := by
          refine setLIntegral_mono' hmSImpl fun t ht => ?_
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [logHeightLeFinrank t ht] with n hn
          rw [Set.indicator_of_mem hn]
      _ ≤ liminf (fun n => ∫⁻ t in (↑S)ᶜ, (R n).indicator F t) atTop :=
          lintegral_liminf_le fun n => (ENNReal.measurable_ofReal.comp hmeas).indicator
            (measurableSetMemBall S (r n))
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (4 * Real.pi * δ + 1 / ((n : ℝ) + 1))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          calc ∫⁻ t in (↑S)ᶜ, (R n).indicator F t ≤ ∫⁻ t, (R n).indicator F t :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ t in R n, F t := lintegral_indicator (measurableSetMemBall S (r n)) _
            _ = ENNReal.ofReal (∫ t in R n, relativeInequalityAtDet w t) :=
                (ofReal_integral_eq_lintegral_ofReal (hint n)
                  ((ae_restrict_iff' (measurableSetMemBall S (r n))).2
                    (Eventually.of_forall fun t ht => hnn t (hsub n ht)))).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal (4 * Real.pi * δ) := by
          refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)
          simpa using (tendsto_const_nhds (x := 4 * Real.pi * δ)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : 0 ≤ᵐ[volume.restrict (↑S : Set ℂ)ᶜ] relativeInequalityAtDet w :=
    (ae_restrict_iff' hmSImpl).2 (Eventually.of_forall hnn)
  have hint' : IntegrableOn (relativeInequalityAtDet w) (↑S)ᶜ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae).2 (hENNRealIdentity_4.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint', ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hae hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hδ hENNRealIdentity_4

end Arithmetic.MilnorWood.Order
