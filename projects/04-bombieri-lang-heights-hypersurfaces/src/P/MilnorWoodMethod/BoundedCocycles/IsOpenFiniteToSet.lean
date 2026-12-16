import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.MilnorWood.Order

private lemma continuousOnInProof_2 {w : ℂ → ℝ} {s : Set ℂ} (hw : ContDiffOn ℝ 2 w s) (hs : IsOpen s) :
    ContinuousOn (relativeInequalityAtDet w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma jumpNonneg (g : ℂ → ℝ) (β : Option ℂ) (r : ℝ) :
    0 ≤ jumpInProof_2 (fun t v => √(g t) * ‖v‖) β r :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

private lemma mulLtNorm (S : Finset ℂ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * η < ‖b' - b‖ := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ := by
    refine Eventually.and (Iic_mem_nhds one_pos : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1) ?_
    rw [Filter.eventually_all_finset]
    intro b _
    rw [Filter.eventually_all_finset]
    intro b' _
    by_cases hb : b' = b
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have hd : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
      filter_upwards [Iio_mem_nhds (half_pos hd)] with r hr _
      have hr' : r < ‖b' - b‖ / 2 := hr
      linarith
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ :=
    nhdsWithin_le_nhds h
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (h'.and self_mem_nhdsWithin).exists
  exact ⟨η, h3, h1, h2⟩

theorem isOpenFiniteToSet : SubalgebraConditionCondition_10 := by
  intro closedBallInProof_4 corollariesInProof_535 hCompInProof_8 S w a m δ K hw ha hFderivIdentity_3 hm
  have hSo : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨hint, hENNRealGt⟩ := corollariesInProof_535 S w δ hw
  have fderivInProof_20 : ∀ t ∉ S, 0 ≤ relativeInequalityAtDet w t := hw.2.1
  have hcont : ContinuousOn (relativeInequalityAtDet w) (↑S)ᶜ := continuousOnInProof_2 hw.1 hSo
  obtain ⟨η, hη, hOneBound_22, hsep⟩ := mulLtNorm S
  have hR : 0 < ∑ b ∈ S, ‖b‖ + 2 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < (S.insertNone.card : ℝ) * |K| + 1 := by positivity
  obtain ⟨ε', hε', hInsertNoneCard⟩ : ∃ ε', 0 < ε' ∧ ((S.insertNone.card : ℝ) * |K| + 1) * ε' = ε :=
    ⟨ε / ((S.insertNone.card : ℝ) * |K| + 1), div_pos hε hc, mul_div_cancel₀ ε hc.ne'⟩
  let ρ : Option ℂ → ℝ := fun β => β.elim (∑ b ∈ S, ‖b‖ + 2)⁻¹ fun _ => η
  have hρ : ∀ β, 0 < ρ β := fun β => by cases β <;> simp [ρ, hη, hR]
  have hchoice : ∀ β, ∃ r, 0 < r ∧ r < ρ β ∧ jumpInProof_2 (fun t v => √(relativeInequalityAtDet w t) * ‖v‖) β r ≤ ε' ∧
      (β ∈ S.insertNone →
        |jumpInProof_2 (fun t => a t) β r - m β| ≤ K * jumpInProof_2 (fun t v => √(relativeInequalityAtDet w t) * ‖v‖) β r) := by
    intro β
    have logHeightLeFinrank : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 < r ∧ r < ρ β) ∧ (β ∈ S.insertNone →
        |jumpInProof_2 (fun t => a t) β r - m β| ≤ K * jumpInProof_2 (fun t v => √(relativeInequalityAtDet w t) * ‖v‖) β r) := by
      refine Eventually.and (Ioo_mem_nhdsGT (hρ β)) ?_
      by_cases hβ : β ∈ S.insertNone
      · exact (hm β hβ).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hβ
    obtain ⟨r, ⟨⟨h0, h1⟩, h3⟩, h2⟩ :=
      (logHeightLeFinrank.and_frequently (hCompInProof_8 S (relativeInequalityAtDet w) β ε' hcont fderivInProof_20 hint hε')).exists
    exact ⟨r, h0, h1, h2, h3⟩
  choose r hr0 hRStrictBound_2 hchoice_2 hrm using hchoice
  have hgeom : ∀ b ∈ S, ‖b‖ + r (some b) < (r none)⁻¹ ∧
      ∀ b' ∈ S, b' ≠ b → r (some b) + r (some b') < ‖b' - b‖ := by
    intro b hb
    have depGt_2 : r (some b) < η := hRStrictBound_2 (some b)
    refine ⟨?_, fun b' hb' hNeInProof => ?_⟩
    · have hn : r none < (∑ b ∈ S, ‖b‖ + 2)⁻¹ := hRStrictBound_2 none
      have hn' : ∑ b ∈ S, ‖b‖ + 2 < (r none)⁻¹ := (lt_inv_comm₀ (hr0 none) hR).1 hn
      have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hb
      linarith
    · have hInsertNone : r (some b') < η := hRStrictBound_2 (some b')
      have := hsep b hb b' hb' hNeInProof
      linarith
  obtain ⟨hIsIntegralEqBy_12, hContDiffAt⟩ := closedBallInProof_4 S a r ha hr0 hgeom
  have hUS : ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht htsImpl =>
    ht.2 (mem_iUnion₂.2 ⟨t, htsImpl, mem_ball_self (hr0 _)⟩)
  have measurableSetInProof_34 : MeasurableSet (ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball)
  have hsum : |∑ β ∈ S.insertNone, jumpInProof_2 (fun t => a t) β (r β)| ≤ 2 * δ := by
    have h1 : |∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), fderivInProof_7 a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), |fderivInProof_7 a t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fderivInProof_7 a)
    have h2 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), 2 * Real.pi * |fderivInProof_7 a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), relativeInequalityAtDet w t :=
      setIntegral_mono_on (hIsIntegralEqBy_12.abs.const_mul _) (hint.mono_set hUS) measurableSetInProof_34
        fun t ht => hFderivIdentity_3 t (hUS ht)
    have h3 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), relativeInequalityAtDet w t ≤
        ∫ t in (↑S)ᶜ, relativeInequalityAtDet w t :=
      setIntegral_mono_set hint ((ae_restrict_iff' hSo.measurableSet).2
        (Eventually.of_forall fderivInProof_20)) hUS.eventuallyLE
    rw [integral_const_mul] at h2
    rw [hContDiffAt, abs_neg] at h1
    have hpi := Real.pi_pos
    nlinarith
  have htermImpl : ∀ β ∈ S.insertNone, |m β - jumpInProof_2 (fun t => a t) β (r β)| ≤ |K| * ε' := by
    intro β hβ
    have h0 := jumpNonneg (relativeInequalityAtDet w) β (r β)
    rw [abs_sub_comm]
    calc _ ≤ K * jumpInProof_2 (fun t v => √(relativeInequalityAtDet w t) * ‖v‖) β (r β) := hrm β hβ
      _ ≤ |K| * jumpInProof_2 (fun t v => √(relativeInequalityAtDet w t) * ‖v‖) β (r β) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * ε' := mul_le_mul_of_nonneg_left (hchoice_2 β) (abs_nonneg K)
  have hdiff : |∑ β ∈ S.insertNone, m β - ∑ β ∈ S.insertNone, jumpInProof_2 (fun t => a t) β (r β)| ≤
      S.insertNone.card * (|K| * ε') := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ β ∈ S.insertNone, |m β - jumpInProof_2 (fun t => a t) β (r β)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _β ∈ S.insertNone, |K| * ε' := Finset.sum_le_sum htermImpl
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub := abs_sub_abs_le_abs_sub (∑ β ∈ S.insertNone, m β)
    (∑ β ∈ S.insertNone, jumpInProof_2 (fun t => a t) β (r β))
  have hValueNonneg_77 : 0 ≤ |K| * ε' := by positivity
  nlinarith

end Arithmetic.MilnorWood.Order
