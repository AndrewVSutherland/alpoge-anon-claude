import P.SiegelModularVarieties.ThetaSeriesAnalysis.ContainsSpecialLinear
import P.SiegelModularVarieties.ThetaSeriesAnalysis.FderivIdentity
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialPolynomial

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelOptimalBounds.DeprecatedContDiffTheory
open SiegelModularVarieties Finset Matrix Complex Metric MaxSynthPendingDepthDifferentiableTheory.A
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg)
open SiegelModularVarieties.N (MatrixDiagonalCondition)
open scoped ContDiff
variable {g : ℕ}

theorem powLeNonnegative (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ nonnegativeInProof g ∧ (7 * g + 1 : ℝ) ^ g ≤ nonnegativeInProof g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ nonnegativeInProof g ∧ (16 : ℝ) ≤ nonnegativeInProof g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ nonnegativeInProof g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (topEqLam g).1
  have h2 : 2 ^ 4 ≤ nonnegativeInProof g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ nonnegativeInProof g := (topEqLam g).1
  have h4 : _ ≤ nonnegativeInProof g := (topEqLam g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem symLeMin (v : submoduleInProof_9 g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem symIdentity_16 (v : submoduleInProof_9 g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [symLeMin v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [symLeMin v h.le]; exact dif_neg h.not_ge

theorem symIdentity_29 (i j : Fin g) : ∃ p, ∀ v : submoduleInProof_9 g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => symLeMin v h⟩) fun h => ⟨_, fun v => (symIdentity_16 v i j).trans (symLeMin v h)⟩

theorem matrixLogIdentity (t : EncArrTopEncData g → ℝ) (p : matrixInProof_34 g) : (mvPolynomialPolynomial_3 t p).re = matrixLog p t := by simp [mvPolynomialPolynomial_3]
theorem pointSubmoduleIdentity_3 (t : EncArrTopEncData g → ℝ) (p : matrixInProof_34 g) : (mvPolynomialPolynomial_3 t p).im = pointSubmodule_2 p.1.1 p.1.2 t := by simp [mvPolynomialPolynomial_3]

theorem maxIdentity_10 {t : EncArrTopEncData g → ℝ} {u : submoduleInProof_9 g} (h1 : ∀ p, matrixLog p t = (u p).re) (h2 : ∀ i j, i ≤ j → pointSubmodule_2 i j t = matrixInProof_43 u i j) : mvPolynomialPolynomial_3 t = u :=
  funext fun p => Complex.ext ((matrixLogIdentity t p).trans (h1 p)) ((pointSubmoduleIdentity_3 t p).trans ((h2 _ _ p.2).trans (congrArg im (symLeMin u p.2))))

theorem matrixBound_109 {t : EncArrTopEncData g → ℝ} {v : submoduleInProof_9 g} {ρ : ℝ} (h : v ∈ closedBall (mvPolynomialPolynomial_3 t) ρ) (i j : Fin g) : |matrixInProof_43 v i j - pointSubmodule_2 i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [matrixInProof_43, symIdentity_16, pointSubmodule_2, sumCongrMulRightCommEq] at this
  rw [matrixInProof_43, symLeMin v l, ← pointSubmoduleIdentity_3 t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - mvPolynomialPolynomial_3 t) _).trans (mem_closedBall_iff_norm.1 h))

theorem matrixBound_61 {t : EncArrTopEncData g → ℝ} {v : submoduleInProof_9 g} (h : v ∈ closedBall (mvPolynomialPolynomial_3 t) (1 / (nonnegativeInProof g : ℝ) ^ 3)) :
    v ∈ mvPowerSeries g ∧ ∀ i, ddImpl i t ≤ 2 * matrixInProof_43 v i i := by
  obtain ⟨a, b, c, d⟩ := isOpenMemTarget (Y := matrixInProof_43 v) (aevalIdentity t) (one_le_pow₀ (by norm_num)) (ptsLeDetIdentity t) (powLeNonnegative g).1 (matrixBound_109 h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - mvPolynomialPolynomial_3 t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (nonnegativeInProof g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(powLeNonnegative g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, matrixLogIdentity] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (matrixLog p t), show |matrixLog p t| < 1 from oneStrictBound_14 _]

theorem nonnegativeBound_11 {v Δ : submoduleInProof_9 g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : matrixInProof_34 g, ‖Δ p‖ ≤ a * min (matrixInProof_43 v p.1.1 p.1.1) (matrixInProof_43 v p.1.2 p.1.2) ^ 2) :
    minAnalyticAt v Δ ≤ (nonnegativeInProof g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (cardLeMul_5 g)).trans ?_) a0
  have h1 := (powLeNonnegative g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ nonnegativeInProof g := by nlinarith
  push_cast
  nlinarith

theorem nonnegativeLeMul {v Δ : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (nonnegativeInProof g : ℝ) ^ 4 * minAnalyticAt v Δ ≤ 1 / 2 * a := by
  have inlInr_2 : (0 : ℝ) < nonnegativeInProof g := by linarith [(powLeNonnegative g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (nonnegativeBound_11 (a := a * (nonnegativeInProof g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ inlInr_2.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (hvImpl.1 _).le (hvImpl.1 _).le))

theorem contDiffGt_7 (p : matrixInProof_34 g) : ContDiff ℝ ω fun t => mvPolynomialPolynomial_3 t p :=
  contDiffInProof_5 (by simp only [matrixLogIdentity]; exact contDiffInProof_4 (addMemContDiff g).2 (powBoundInProof_348 (expMemSubmodule (.inl p))))
    (by simp only [pointSubmoduleIdentity_3]; exact contDiffInProof_4 (addMemContDiff g).2 (intermediateFieldGt (List.subset_append_right _ (SubmoduleFinrankCondition g)) (pointSubmoduleMemPow p.1.1 p.1.2)))

theorem detLog {ψ : submoduleInProof_9 g → submoduleInProof_9 g} {δ : matrixInProof_34 g → submoduleInProof_9 g → submoduleInProof_9 g} (hs : ∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ mvPowerSeries g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (EncArrTopEncData g → ℝ) → submoduleInProof_9 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ mvPowerSeries g ∧ T t + ψ (T t) = mvPolynomialPolynomial_3 t) ∧
      (∀ p, MatrixDiagonalCondition p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => mvPolynomialPolynomial_3 t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (matrixLog p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (isUnitIffEval i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (eeImpl (k + 1)) t ξ| ≤ Λ) → minAnalyticAt (T t) (fderiv ℝ T t ξ) ≤ (nonnegativeInProof g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := powLeNonnegative g
  have inlInr_2 : (0 : ℝ) < nonnegativeInProof g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ nonnegativeInProof g := by nlinarith
  have constInProof : 3 * (g : ℝ) + 1 ≤ nonnegativeInProof g := by nlinarith
  have e0 : 0 < 1 / (nonnegativeInProof g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (nonnegativeInProof g : ℝ) ^ 3 = nonnegativeInProof g * (1 / (nonnegativeInProof g : ℝ) ^ 4) := by field_simp
  have e2 : (nonnegativeInProof g : ℝ) ^ 2 * ((nonnegativeInProof g : ℝ) ^ 2 * (1 / (nonnegativeInProof g : ℝ) ^ 4)) = 1 := by field_simp
  have analyticAtGtPolynomial : ∀ v ∈ mvPowerSeries g, AnalyticAt ℂ ψ v := fun v hvImpl => AnalyticAt.pi fun p => (hs p v hvImpl).1
  have dp : ∀ v ∈ mvPowerSeries g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (nonnegativeInProof g : ℝ) ^ 4 * minAnalyticAt v Δ := fun v hvImpl Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v hvImpl).1.differentiableAt]
    exact (hs p v hvImpl).2.2 Δ
  have hf : ∀ v ∈ mvPowerSeries g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v hvImpl Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v hvImpl Δ p).trans (nonnegativeLeMul hvImpl (norm_nonneg _) (norm_le_pi_norm Δ))
  have smImpl : ∀ v ∈ mvPowerSeries g, ‖ψ v‖ ≤ 1 / (nonnegativeInProof g : ℝ) ^ 4 := fun v hvImpl => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v hvImpl).2.1
  obtain ⟨τ, hτ⟩ := fderivIdentity (R := mvPowerSeries g) (ψ := ψ) (ρ := 1 / (nonnegativeInProof g : ℝ) ^ 3) (by positivity) fun v hvImpl =>
    ⟨analyticAtGtPolynomial v hvImpl, (smImpl v hvImpl).trans (by rw [e1]; nlinarith), hf v hvImpl⟩
  replace hτ := fun t => hτ (mvPolynomialPolynomial_3 t) fun v hvImpl => (matrixBound_61 hvImpl).1
  have mulBoundInProof : ContDiff ℝ ω (mvPolynomialPolynomial_3 (g := g)) := contDiff_pi.2 contDiffGt_7
  have EvalPderivCondition := contDiffGt_2 (fun t => (hτ t).1) mulBoundInProof
  have FlipClosedCondition := fun t => matrixBound_61 (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (mvPolynomialPolynomial_3 t)) t ξ + fderiv ℂ ψ (τ (mvPolynomialPolynomial_3 t)) (fderiv ℝ (fun t => τ (mvPolynomialPolynomial_3 t)) t ξ) =
      fun k => fderiv ℝ (fun t => mvPolynomialPolynomial_3 t k) t ξ := fun t ξ => by
    have d := EvalPderivCondition.differentiable (by simp) t
    have c := differentiableAtEqFderiv (T := fun t => τ (mvPolynomialPolynomial_3 t)) (analyticAtGtPolynomial _ (FlipClosedCondition t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => mvPolynomialPolynomial_3 t) t = _ from fderiv_pi fun p => (contDiffGt_7 p).differentiable (by simp) t]
    rfl
  refine ⟨_, EvalPderivCondition, fun t => ⟨(FlipClosedCondition t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => xEqY_49 (hf _ (FlipClosedCondition t).1) ?_, fun t ξ Λ hValueNonneg_39 h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩
    have sp : sym (isTranscendenceBasisEqTrdeg p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => symLeMin _ h) fun h =>
      (symIdentity_16 _ i j).trans ((symLeMin _ h).trans (s1.apply i j))
    have u : submonoidInProof_5 ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have y0Impl : ∀ i j, matrixInProof_43 (isTranscendenceBasisEqTrdeg p) i j = iioInProof ν d i j := fun i j => by
      rw [matrixInProof_43, sp, ← diagonalIdentity_4, ← a7]; rfl
    have analyticAtInProof := mulIdentity_201 u a4Impl fun i j _ => y0Impl i j
    obtain ⟨t0, b1Impl, b2Impl, b3Impl⟩ := pointSubmoduleIdentity_2 (Y := matrixInProof_43 (isTranscendenceBasisEqTrdeg p)) (η := 0) (fun q => (isTranscendenceBasisEqTrdeg p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 a4Impl ackBound_2 ackBound_3 (fun i => by linarith [a4Impl i]) fun i j h => by simp [analyticAtInProof i j h]
    have e := maxIdentity_10 b1Impl b3Impl
    have dfInProof : isTranscendenceBasisEqTrdeg p ∈ mvPowerSeries g := (matrixBound_61 (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : isTranscendenceBasisEqTrdeg p + ψ (isTranscendenceBasisEqTrdeg p) ∈ closedBall (mvPolynomialPolynomial_3 t0) (1 / (nonnegativeInProof g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact smImpl _ dfInProof
    have dl : ∀ i, 8 * (nonnegativeInProof g * (1 / (nonnegativeInProof g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (ptsLeDetIdentity t0).one i
      simp only [b2Impl, analyticAtInProof i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ inlInr_2
      have k : 0 < (nonnegativeInProof g : ℝ) ^ 2 * (1 / (nonnegativeInProof g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (a4Impl i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (nonnegativeInProof g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right n2Impl e0.le
    obtain ⟨t, c1, -, c3Impl⟩ := pointSubmoduleIdentity_2 (Y := matrixInProof_43 (isTranscendenceBasisEqTrdeg p + ψ (isTranscendenceBasisEqTrdeg p))) (fun q => ((isTranscendenceBasisEqTrdeg p + ψ (isTranscendenceBasisEqTrdeg p)) q).re) (fun q => by
        have k1Impl := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (smImpl _ dfInProof))
        have k2Impl : 1 / (nonnegativeInProof g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(isTranscendenceBasisEqTrdeg p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 a4Impl ackBound_2 ackBound_3 dl
      fun i j h => (castNonnegMulLeMulOfNonnegRight u dl (by positivity) e0.le (fun i j h => by rw [← y0Impl, ← b3Impl i j h]; exact matrixBound_109 nb i j)
        (η.trans (by linarith [mul_pos inlInr_2 e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ dfInProof (maxIdentity_10 c1 c3Impl).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (FlipClosedCondition t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have finsuppStrictBound : ∀ Δ, 0 ≤ minAnalyticAt (τ (mvPolynomialPolynomial_3 t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (mvPolynomialPolynomial_3 t)) t ξ = Δ at k ⊢
    have k1Impl := nonnegativeLeMul (FlipClosedCondition t).1 (mul_nonneg e0.le (finsuppStrictBound Δ)) (dp _ (FlipClosedCondition t).1 Δ)
    have k2Impl : minAnalyticAt (τ (mvPolynomialPolynomial_3 t)) Δ ≤ minAnalyticAt (τ (mvPolynomialPolynomial_3 t)) (Δ + fderiv ℂ ψ (τ (mvPolynomialPolynomial_3 t)) Δ) + minAnalyticAt (τ (mvPolynomialPolynomial_3 t)) (fderiv ℂ ψ (τ (mvPolynomialPolynomial_3 t)) Δ) := by
      simp only [minAnalyticAt, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have k3 := nonnegativeBound_11 (v := τ (mvPolynomialPolynomial_3 t)) (Δ := fun k => fderiv ℝ (fun t => mvPolynomialPolynomial_3 t k) t ξ) (a := (nonnegativeInProof g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have differentiableOnGtEval : ∀ {f : MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 (EncArrTopEncData g)} {D}, f ∈ MaxSynthPendingDepthDifferentiableTheory.W (ModelSequenceOfBlowupsCondition g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((contDiffInProof_4 (addMemContDiff g).2 h).differentiable (by simp)) t
        refine (fderivBound_2 (x := matrixLog p) (differentiableOnGtEval (powBoundInProof_348 (expMemSubmodule (.inl p)))) (differentiableOnGtEval (intermediateFieldGt (List.subset_append_right _ (SubmoduleFinrankCondition g))
          (pointSubmoduleMemPow p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (fderivPointSubmodule h2 h3 _ _)).trans ?_)
        have g1 := (ptsLeDetIdentity t).one p.1.1
        have m : 4 ^ g * ddImpl p.1.1 t ≤ (nonnegativeInProof g : ℝ) ^ 2 * min (matrixInProof_43 (τ (mvPolynomialPolynomial_3 t)) p.1.1 p.1.1) (matrixInProof_43 (τ (mvPolynomialPolynomial_3 t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * ddImpl p.1.1 t ≤ (nonnegativeInProof g : ℝ) ^ 2 * matrixInProof_43 (τ (mvPolynomialPolynomial_3 t)) j j := fun j hj => by
            have q1Impl := mul_le_mul_of_nonneg_left ((ptsLeDetIdentity t).le _ j hj) (zero_le_one.trans c1)
            have q2Impl := mul_le_mul_of_nonneg_left ((FlipClosedCondition t).2 j) (sq_nonneg (nonnegativeInProof g : ℝ))
            have q3Impl := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (nonnegativeInProof g : ℝ) ^ 2 by nlinarith) ((ptsLeDetIdentity t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * ddImpl p.1.1 t = A at g1 m ⊢
        generalize min (matrixInProof_43 (τ (mvPolynomialPolynomial_3 t)) p.1.1 p.1.1) (matrixInProof_43 (τ (mvPolynomialPolynomial_3 t)) p.1.2 p.1.2) = y at m ⊢
        have q1Impl := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) hValueNonneg_39
        have q2Impl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) hValueNonneg_39
        have q3Impl := mul_le_mul constInProof q2Impl (by positivity) inlInr_2.le
        linarith
    rw [k] at k2Impl
    rw [mul_left_comm] at k1Impl
    linarith [le_of_mul_le_mul_left k1Impl e0]

end SiegelOptimalBounds.DeprecatedContDiffTheory
