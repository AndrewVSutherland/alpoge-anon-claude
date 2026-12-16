import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic.Log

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

private lemma analyticAtGtMvPolynomial_4 {m N : ℕ} {x : Space m} {χ : Space m → Space N} (hχ : AnalyticAt ℂ χ x)
    (q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun ξ => MvPolynomial.eval (χ ξ) q) x :=
  (AnalyticOnNhd.eval_mvPolynomial q (χ x) (mem_univ _)).comp hχ

private lemma analyticAtGt_5 {N n m : ℕ} (C : Pair N n) {x : Space m} {χ : Space m → Space N}
    {b : Space m → Fin n → Space C.R} (hχ : AnalyticAt ℂ χ x) (hb : ∀ j r, AnalyticAt ℂ (fun ξ => b ξ j r) x)
    (a : Fin (n + 1)) (i : Fin C.P) : AnalyticAt ℂ (fun ξ => C.finrankEqLogHeight (χ ξ) (b ξ) a i) x := by
  cases a using Fin.cases with
  | zero => simpa only [Pair.finrankEqLogHeight, Fin.cons_zero] using analyticAtGtMvPolynomial_4 hχ (C.euler i)
  | succ j =>
    simp only [Pair.finrankEqLogHeight, Fin.cons_succ, sumEqRange]
    exact Finset.analyticAt_fun_sum _ fun r _ => (hb j r).mul (analyticAtGtMvPolynomial_4 hχ _)

private lemma analyticAtGtConjIdentity {n M k P : ℕ} {x : Space n} (l : Fin M → (Fin k → Fin P) → ℂ)
    {y : Space n → Space M} {B : Space n → Fin k → Space P} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => conjIdentity l (y ξ) (B ξ)) x := by
  simp only [conjIdentity, adjugateEqPerm, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem frameSpace : ConeConditionPtsConditionCondition := by
  intro reflInProof_11 fderivInProof_19 _ sigmaInProof_5 kInProof_3 formHeightInProof_14 hquotInProof arithmeticEffectiveForm_62 M n C Z u δ hn hδ hD finrankLog_3
  obtain ⟨K, hK⟩ := kInProof_3 (M + 1) n C
  let C' : ConeSpaceToConeEqnData (M + 1) n := ⟨C, K, hK⟩
  let y : Space n × ℂ → Space (M + 1) := Z.matrixIdentity_3 u.num 1
  let c : Space n × ℂ → Fin n → Space C.R := fun p j => Z.matrixIdentity_3 (u.lift j) 1 p
  let P : Space n × ℂ → ℂ := fun p => conjIdentity u.coeff (y p) (C.finrankEqLogHeight (y p) (c p))
  let w : Space n × ℂ → ℝ := fun p =>
    C.logDetIdentity δ (C'.sInfPtsCondition δ) (y p) (c p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨a, ha⟩ := (formHeightInProof_14 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have hMaxEqBy_2 : ∀ x, C'.sInfPtsCondition δ x ≤ max a 0 := by
    intro x
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.PtsCondition_2 δ ψ ∧ ψ x = a}
    · exact (csInf_le hb ⟨fun _ => a, ha, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have hEvalGtElim : ∀ p ∈ Z.pts, 0 < detIdentity (y p) ∧ 0 < cardEqT (C.finrankEqLogHeight (y p) (c p)) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hb := u.basis p hp
    have hY : 0 < detIdentity (y p) := valuePos_31 hb.1.1.1
    have hG : 0 < cardEqT (C.finrankEqLogHeight (y p) (c p)) := (((fderivInProof_19 C.P (n + 1)).1 _).2.1).2 hb.2.2
    have hX : 0 < 1 + detIdentity p.1 := by
      have : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : detIdentity (y p) * cardEqT (C.finrankEqLogHeight (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + detIdentity p.1)) := (hB p hp _ rfl).1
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
  refine ⟨w, (1 + δ) * Real.log B + max a 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have addBoundCls : AnalyticOnNhd ℂ t U := ((reflInProof_11 n U hU).1 t htd).1
    let χ : Space n → Space (M + 1) := fun ξ => y (ξ, t ξ)
    let b : Space n → Fin n → Space C.R := fun ξ => c (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => analyticOnNhdGtMatrixIdentity Z htp addBoundCls u.num 1 i
    have hbj : ∀ j r, AnalyticOnNhd ℂ (fun ξ => b ξ j r) U := fun j r =>
      analyticOnNhdGtMatrixIdentity Z htp addBoundCls (u.lift j) 1 r
    have hb : AnalyticOnNhd ℂ b U := AnalyticOnNhd.pi fun j => AnalyticOnNhd.pi fun r => hbj j r
    have matrixInProof_954 : ∀ ξ ∈ U, ∀ j, fderiv ℂ χ ξ (tendstoGtAtTop_3 j) = sumEqRange C.field (χ ξ) (b ξ j) :=
      u.supportMemIdeal U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      analyticAtGtConjIdentity u.coeff (fun i => analyticOnNhdGtMatrixIdentity Z htp addBoundCls u.num 1 i ξ hξ)
        (analyticAtGt_5 C (hχ ξ hξ) fun j r => hbj j r ξ hξ)
    refine arithmeticEffectiveForm_62 (M + 1) n C' δ U χ b (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hb hg ?_
    intro s hs
    have hbs := u.basis _ (htp s hs)
    have hframe : spaceInProof χ s = Fin.cons (χ s) fun j => sumEqRange C.field (χ s) (b s j) := by
      simp only [spaceInProof, matrixInProof_954 s hs]
    refine ⟨?_, hbs.2, fun j => (matrixInProof_954 s hs j).symm, ?_, rfl, ?_⟩
    · rw [hframe]
      exact ((sigmaInProof_5 (M + 1) n C (χ s) hbs.1.1).2.1 (b s) hbs.2).2.1 hbs.1
    · intro h0
      change P (s, t s) = 0 at h0
      have h2 := (hEvalGtElim _ (htp s hs)).2.2.2
      rw [h0, norm_zero] at h2
      norm_num at h2
    · obtain ⟨D, hPolynomialIdentity_15⟩ := hD (s, t s) (htp s hs)
      obtain ⟨v, hvImpl⟩ := ((sigmaInProof_5 (M + 1) n C (χ s) hbs.1.1).2.2.1 hbs.1).2
      have hUs : U ∈ 𝓝 s := hU.mem_nhds hs
      have hχs : Tendsto χ (𝓝 s) (𝓝[C.pts] (χ s)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hχ s hs).continuousAt.tendsto,
          Filter.mem_of_superset hUs fun r hr => (u.basis _ (htp r hr)).1.1⟩
      have logHeightLeFinrank : ∀ᶠ r in 𝓝 s, r ∈ U ∧ C.DerivCondition (χ r) D ∧ C.MatrixSubCondition (χ r) v :=
        Filter.Eventually.and hUs (((hχ s hs).continuousAt.tendsto.eventually hPolynomialIdentity_15).and (hχs.eventually hvImpl))
      obtain ⟨O, hSchemeEqO, hOo, hSMemO⟩ := _root_.eventually_nhds_iff.1 logHeightLeFinrank
      refine ⟨D + v, ?_⟩
      filter_upwards [hOo.mem_nhds hSMemO] with r hr φ hφ
      obtain ⟨δ', hFilterMonoNhdsWithinLeNhds, hLe_2⟩ := (((formHeightInProof_14 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, listHeightLog, hh⟩ := finrankLog_3 δ' hLe_2
      have filterInProof_55 : ∀ r' ∈ O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -(D + v) ≤ φ (χ r') := by
        rintro r' ⟨hValuationIdentity_28, frameInProof_106⟩
        obtain ⟨frameInProof_108, hDr, hVrEqExp⟩ := hSchemeEqO r' hValuationIdentity_28
        have := hquotInProof (M + 1) n C' δ' φ (χ r') D v (by linarith) hFilterMonoNhdsWithinLeNhds
          (u.basis _ (htp r' frameInProof_108)).1 hDr (hh _ (htp r' frameInProof_108) frameInProof_106) hVrEqExp
        linarith
      have hclImpl : r ∈ closure (O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (denseDistinct listHeightLog).open_subset_closure_inter hOo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) O r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono fun ξ hξ => (hSchemeEqO ξ hξ).1)
          fun ξ hξ => (u.basis _ (htp ξ (hSchemeEqO ξ hξ).1)).1.1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 hclImpl
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall filterInProof_55)
  · intro p hp
    obtain ⟨hY, hG, hToRealEqENNReal_2, hP⟩ := hEvalGtElim p hp
    have hX : 0 < 1 + detIdentity p.1 := by
      have : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : detIdentity (y p) * cardEqT (C.finrankEqLogHeight (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + detIdentity p.1)) := (hB p hp _ rfl).1
    have differentiableOnEqExp := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul hToRealEqENNReal_2.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at differentiableOnEqExp
    have key := mul_le_mul_of_nonneg_left differentiableOnEqExp (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := hMaxEqBy_2 (y p)
    simp only [w, Pair.logDetIdentity]
    push_cast
    linarith

end Arithmetic.Hyperbolic.Log
