import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic

private lemma denseDistinct {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) :
    Dense {ξ : Space n | MvPolynomial.eval ξ h ≠ 0} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨z, hz⟩
  by_contra hempty
  have hzeroImpl : (fun ξ : Space n => MvPolynomial.eval ξ h) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hO.mem_nhds hz] with ξ hξ
    by_contra hNeInProof
    exact hempty ⟨ξ, hξ, hNeInProof⟩
  have hallImpl := (AnalyticOnNhd.eval_mvPolynomial h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) hzeroImpl
  exact hh (MvPolynomial.funext fun ξ => by simpa using hallImpl (mem_univ ξ))

private lemma valuePos_31 {k : ℕ} {y : Space k} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩

private lemma analyticOnNhdGtDerivation {n : ℕ} {U : Set (Space n)} {t : Space n → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AnalyticOnNhd ℂ (fun ξ => derivationInProof_2 S (ξ, t ξ)) U := by
  intro ξ hξ
  simp only [derivationInProof_2, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((AnalyticOnNhd.eval_mvPolynomial _) ξ (mem_univ ξ)).mul ((ht ξ hξ).pow k)

private lemma analyticOnNhdGtMatrixIdentity {n : ℕ} (Z : UniformlyEncardCondition n) {U : Set (Space n)} {t : Space n → ℂ}
    (hZImpl : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.pts) (ht : AnalyticOnNhd ℂ t U) {ι : Type}
    (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (i : ι) :
    AnalyticOnNhd ℂ (fun ξ => Z.matrixIdentity_3 S e (ξ, t ξ) i) U := fun ξ hξ =>
  (analyticOnNhdGtDerivation ht (S i) ξ hξ).div
    (((AnalyticOnNhd.eval_mvPolynomial Z.metricStrictBound) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (hZImpl ξ hξ).2)

private lemma analyticAtGtConjIdentity {n M k : ℕ} {x : Space n} (l : Fin M → (Fin k → Fin M) → ℂ)
    {y : Space n → Space M} {B : Space n → Fin k → Space M} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => conjIdentity l (y ξ) (B ξ)) x := by
  simp only [conjIdentity, adjugateEqPerm, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem frameSpace : ConeConditionPtsConditionCondition := by
  intro reflInProof_11 fderivInProof_19 _ kInProof_3 formHeightInProof_14 hquotInProof arithmeticEffectiveForm_62 M n C Z u δ hn hδ hD finrankLog_3
  obtain ⟨K, hK⟩ := kInProof_3 (M + 1) n C
  let C' : ConeSpaceToConeEqnData (M + 1) n := ⟨C, K, hK⟩
  let frame : Space n × ℂ → Fin (n + 1) → Space (M + 1) := fun p a => Z.matrixIdentity_3 (u.num a) u.e p
  let P : Space n × ℂ → ℂ := fun p => conjIdentity u.coeff (u.valuationIdentity_4 p) (frame p)
  let w : Space n × ℂ → ℝ := fun p =>
    logDetIdentity δ (C'.sInfPtsCondition δ) (u.valuationIdentity_4 p) (frame p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨c, hc⟩ := (formHeightInProof_14 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have hMaxEqBy_2 : ∀ y, C'.sInfPtsCondition δ y ≤ max c 0 := by
    intro y
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.PtsCondition_2 δ ψ ∧ ψ y = a}
    · exact (csInf_le hb ⟨fun _ => c, hc, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have hEvalGtElim : ∀ p ∈ Z.pts, 0 < detIdentity (u.valuationIdentity_4 p) ∧ 0 < cardEqT (frame p) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hfr := u.frame p hp
    have hY : 0 < detIdentity (u.valuationIdentity_4 p) := valuePos_31 hfr.1.1
    have hG : 0 < cardEqT (frame p) := (((fderivInProof_19 (M + 1) (n + 1)).1 (frame p)).2.1).2 hfr.2.2
    have hX : 0 < 1 + detIdentity p.1 := by
      have : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : detIdentity (u.valuationIdentity_4 p) * cardEqT (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + detIdentity p.1)) := (hB p hp).1
    have hprodImpl := lt_of_lt_of_le (mul_pos hY hG) hcmp
    have hQ : 0 ≤ ‖P p‖ ^ 2 * (1 + detIdentity p.1) := by positivity
    have hToRealEqENNReal_2 : 0 < B := by
      by_contra hNatDegreeLeN_3
      rw [not_lt] at hNatDegreeLeN_3
      nlinarith [mul_le_mul_of_nonneg_right hNatDegreeLeN_3 hQ]
    refine ⟨hY, hG, hToRealEqENNReal_2, ?_⟩
    by_contra hP
    have h0 : ‖P p‖ ^ 2 = 0 := le_antisymm (not_lt.1 hP) (by positivity)
    rw [h0, zero_mul, mul_zero] at hprodImpl
    exact lt_irrefl _ hprodImpl
  refine ⟨w, (1 + δ) * Real.log B + max c 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have addBoundCls : AnalyticOnNhd ℂ t U := ((reflInProof_11 n U hU).1 t htd).1
    have hfi : ∀ a i, AnalyticOnNhd ℂ (fun ξ => Z.matrixIdentity_3 (u.num a) u.e (ξ, t ξ) i) U :=
      fun a i => analyticOnNhdGtMatrixIdentity Z htp addBoundCls (u.num a) u.e i
    let χ : Space n → Space (M + 1) := fun ξ => u.valuationIdentity_4 (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => hfi 0 i
    have matrixInProof_954 : ∀ ξ ∈ U, spaceInProof χ ξ = frame (ξ, t ξ) := u.supportMemIdeal U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      analyticAtGtConjIdentity u.coeff (fun i => hfi 0 i ξ hξ) (fun a i => hfi a i ξ hξ)
    refine arithmeticEffectiveForm_62 (M + 1) n C' δ U χ (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hg ?_
    intro s hs
    refine ⟨by rw [matrixInProof_954 s hs]; exact u.frame _ (htp s hs), ?_, by simp only [w]; rw [matrixInProof_954 s hs], ?_⟩
    · intro h0
      have := (hEvalGtElim _ (htp s hs)).2.2.2
      simp only [h0, norm_zero] at this
      norm_num at this
    · obtain ⟨D, hPolynomialIdentity_15⟩ := hD (s, t s) (htp s hs)
      obtain ⟨W, hWD, isOpenInProof_31, hsWImpl⟩ := _root_.eventually_nhds_iff.1 hPolynomialIdentity_15
      refine ⟨D, ?_⟩
      have hSo : IsOpen (U ∩ χ ⁻¹' W) := hχ.continuousOn.isOpen_inter_preimage hU isOpenInProof_31
      filter_upwards [hSo.mem_nhds ⟨hs, hsWImpl⟩] with r hr φ hφ
      obtain ⟨δ', hFilterMonoNhdsWithinLeNhds, hLe_2⟩ := (((formHeightInProof_14 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, listHeightLog, hh⟩ := finrankLog_3 δ' hLe_2
      have filterInProof_55 : ∀ r' ∈ (U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -D ≤ φ (χ r') := by
        rintro r' ⟨⟨frameInProof_108, frameInProof_114⟩, frameInProof_106⟩
        exact hquotInProof (M + 1) n C' δ' φ (χ r') D (by linarith) hFilterMonoNhdsWithinLeNhds
          (u.frame _ (htp r' frameInProof_108)).1 (hWD _ frameInProof_114) (hh _ (htp r' frameInProof_108) frameInProof_106)
      have hclImpl : r ∈ closure ((U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (denseDistinct listHeightLog).open_subset_closure_inter hSo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) (U ∩ χ ⁻¹' W) r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono inter_subset_left)
          fun ξ hξ => (u.frame _ (htp ξ hξ.1)).1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 hclImpl
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall filterInProof_55)
  · intro p hp
    obtain ⟨hY, hG, hToRealEqENNReal_2, hP⟩ := hEvalGtElim p hp
    have hX : 0 < 1 + detIdentity p.1 := by
      have : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : detIdentity (u.valuationIdentity_4 p) * cardEqT (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + detIdentity p.1)) := (hB p hp).1
    have differentiableOnEqExp := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul hToRealEqENNReal_2.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at differentiableOnEqExp
    have key := mul_le_mul_of_nonneg_left differentiableOnEqExp (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := hMaxEqBy_2 (u.valuationIdentity_4 p)
    simp only [w, logDetIdentity]
    push_cast
    linarith

end Arithmetic.Hyperbolic
