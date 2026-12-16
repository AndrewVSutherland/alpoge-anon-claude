import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.FinProdFinEquivIsClosedLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

open Complex Metric

theorem hwExp {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (K : ℕ) (K0 : ℝ) (hK0 : 1 ≤ K0)
    (hS : ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, ofRealIdentity_2 l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖ofRealIdentity_2 l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), ofRealIdentity_2 k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1))
    (μ1 : ℕ) (realInProof_50 : ℝ)
    (hB : ∀ v : Fin ((δ + 1) * (K + 1)) → ℂ, ∀ ζ ∈ ({0} : Set ℂ),
      (v ≠ 0 → DifferentiableOnBallCondition_3 μ1 realInProof_50 (1 / 4) (fun u => ∑ j, v j * coeffEqSign δ K j u) ζ) ∧
        ∃ l ≤ μ1, ‖v‖ ≤ realInProof_50 * ‖ofRealIdentity_2 l (fun u => ∑ j, v j * coeffEqSign δ K j u) ζ‖)
    (w : Fin (δ + 1) → Fin N → ℂ) (hw : ∃ u ∈ HsInProof, ballInProof_5 g w u ≠ 0)
    (ζ : ℂ) (hζ : 3 / 4 ≤ ζ.im)
    (hq1Impl : Real.exp 2 * ‖eeImpl ζ‖ ≤ 1 / 4)
    (hq2Impl : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖eeImpl ζ‖ * |realInProof_50| * 4 ^ μ1 ≤ 1 / 2) :
    DifferentiableOnBallCondition_3 μ1 (2 * realInProof_50 + 1) (1 / 4) (ballInProof_5 g w) ζ := by
  obtain ⟨w', hw'⟩ := addEqSum_15 g w ζ
  set q0 := eeImpl ζ with hq0Impl
  set Q := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with hcomapImpl
  have hQ0NeExpNeZero : q0 ≠ 0 := Complex.exp_ne_zero _
  have hNormEqNormPosIff : 0 < ‖q0‖ := norm_pos_iff.2 hQ0NeExpNeZero
  have hQ1Impl : 1 ≤ Q := Real.one_le_exp (by norm_num)
  have hNormIdentity_55 : ‖q0‖ ≤ 1 := by nlinarith
  have hFinProdFinEquiv : 0 ≤ K0 := by linarith
  have hMulNonnegIdentity_10 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two hFinProdFinEquiv)
    (by positivity))
  set x' : Fin ((δ + 1) * (K + 1)) → ℂ := fun i =>
    ofRealIdentity_2 ((finProdFinEquiv.symm i).2 : ℕ) (iteratedDerivEqIteratedFDeriv g w' (finProdFinEquiv.symm i).1) 0 with hx'
  set x : Fin ((δ + 1) * (K + 1)) → ℂ := fun i => x' i * q0 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    with hx
  set H : ℂ → ℂ := fun v => ballInProof_5 g w (ζ + v) with hH
  set E : ℂ → ℂ := fun v => ∑ i, x i * coeffEqSign δ K i v with hE
  set M := ‖x'‖ with hM
  have hAevalEqZero : M * ‖q0‖ ^ K ≤ ‖x‖ := by
    have hp : 0 < ‖q0‖ ^ K := pow_pos hNormEqNormPosIff K
    have h : M ≤ ‖x‖ / ‖q0‖ ^ K := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).2 (fun i => ?_)
      rw [le_div_iff₀ hp]
      calc ‖x' i‖ * ‖q0‖ ^ K ≤ ‖x' i‖ * ‖q0‖ ^ ((finProdFinEquiv.symm i).2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hNormIdentity_55
              (Fin.is_le _)) (norm_nonneg _)
        _ = ‖x i‖ := by simp only [x, norm_mul, norm_pow]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    rwa [le_div_iff₀ hp] at h
  have hcoefImpl : ∀ j : Fin (δ + 1), ∀ l ≤ K, ‖ofRealIdentity_2 l (fun q => ∑ k, w' j k * g k q) 0‖ ≤ M := by
    intro j l hl
    have h := norm_le_pi_norm x' (finProdFinEquiv (j, ⟨l, by omega⟩))
    simp only [x', Equiv.symm_apply_apply] at h
    exact h
  have hxneImpl : x ≠ 0 := by
    intro hx0
    obtain ⟨u, hu, hfu⟩ := hw
    apply hfu
    have hGenIdentity : ∀ j, ∀ q ∈ ball (0 : ℂ) 1, ∑ k, w' j k * g k q = 0 := by
      intro j
      refine (hS (w' j)).1 (fun l hl => ?_)
      have h := congrFun hx0 (finProdFinEquiv (j, ⟨l, by omega⟩))
      simp only [x, x', Pi.zero_apply, Equiv.symm_apply_apply] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ hQ0NeExpNeZero)
    have hu2 : ζ + (u - ζ) = u := by ring
    have h := hw' (u - ζ)
    rw [hu2] at h
    rw [h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hmem : q0 * eeImpl (u - ζ) ∈ ball (0 : ℂ) 1 := by
      rw [hq0Impl, ← singleIdentity_9, hu2]
      exact ballMembership_2 hu
    simp only [iteratedDerivEqIteratedFDeriv]
    rw [hGenIdentity j _ hmem, mul_zero]
  obtain ⟨hFinProdFinEquiv_8, l2Impl, hl2Impl, hxb⟩ := hB x 0 rfl
  obtain ⟨hOneStrictBound_3, -, l1, hl1Impl, -, hLogEqBy_153⟩ := hFinProdFinEquiv_8 hxneImpl
  have differentiableOnBall_4 : DifferentiableOn ℂ H (ball 0 (1 / 2)) :=
    (differentiableOnInProof_5 g hg w).comp (s := ball 0 (1 / 2)) (f := fun v => ζ + v) (by fun_prop)
      (fun v hvImpl => addMembership_16 hζ hvImpl)
  have detFinThree_13 : Differentiable ℂ E := by
    simp only [E, coeffEqSign, eeImpl]
    fun_prop
  have hT : ∀ t ∈ closedBall (0 : ℂ) (1 / 4), ‖H t - E t‖ ≤ C1 * ‖q0‖ * ‖x‖ := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 / 4 := by simpa using ht
    have hee : ‖eeImpl t‖ ≤ Q := by
      rw [JInvariantUnlikelyIntersections.normEqExp]
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (Complex.abs_im_le_norm t)
      have hpi := Real.pi_pos
      have hPiLeFourIdentity := Real.pi_le_four
      nlinarith
    have hq : ‖q0 * eeImpl t‖ ≤ Q * ‖q0‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg q0, norm_nonneg (eeImpl t)]
    have hq4 : ‖q0 * eeImpl t‖ ≤ 1 / 4 := by linarith
    have hEt : E t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
        ofRealIdentity_2 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * eeImpl t) ^ k := by
      simp only [E, sumEqFinProdFinEquiv]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => ofRealIdentity_2 k (fun q => ∑ k', w' j k' * g k' q) 0 *
        (q0 * eeImpl t) ^ k) (K + 1)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [x, x', Equiv.symm_apply_apply, mul_pow]
      rw [show iteratedDerivEqIteratedFDeriv g w' j = fun q => ∑ k', w' j k' * g k' q from rfl]
      ring
    have hHt : H t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * eeImpl t) := by
      simp only [H]
      rw [hw' t]
      rfl
    rw [hHt, hEt, ← Finset.sum_sub_distrib]
    have hj : ∀ j : Fin (δ + 1), ‖t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * eeImpl t) -
        t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
          ofRealIdentity_2 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * eeImpl t) ^ k‖ ≤
        2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
      intro j
      rw [← mul_sub, norm_mul, norm_pow]
      have h1 : ‖t‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hr := (hS (w' j)).2 M (norm_nonneg _) (hcoefImpl j) (q0 * eeImpl t) hq4
      have hKM : 0 ≤ 2 * (K0 * M) := mul_nonneg zero_le_two (mul_nonneg hFinProdFinEquiv (norm_nonneg _))
      calc ‖t‖ ^ (j : ℕ) * ‖∑ k', w' j k' * g k' (q0 * eeImpl t) - ∑ k ∈ Finset.range (K + 1),
            ofRealIdentity_2 k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * eeImpl t) ^ k‖
          ≤ 1 * (2 * (K0 * M) * (2 * ‖q0 * eeImpl t‖) ^ (K + 1)) :=
            mul_le_mul h1 hr (norm_nonneg _) zero_le_one
        _ ≤ 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hKM
    calc _ ≤ ∑ j : Fin (δ + 1), 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => hj j))
      _ = C1 * ‖q0‖ * (M * ‖q0‖ ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcomapImpl]
          push_cast
          ring
      _ ≤ C1 * ‖q0‖ * ‖x‖ := mul_le_mul_of_nonneg_left hAevalEqZero (mul_nonneg hMulNonnegIdentity_10 (norm_nonneg _))
  have argumentInProof : DifferentiableOn ℂ (fun v => H v - E v) (ball 0 (1 / 2)) :=
    differentiableOnBall_4.sub detFinThree_13.differentiableOn
  have hsplit : ∀ l, ofRealIdentity_2 l H 0 = ofRealIdentity_2 l E 0 + ofRealIdentity_2 l (fun v => H v - E v) 0 := by
    intro l
    calc ofRealIdentity_2 l H 0 = ofRealIdentity_2 l (fun v => E v + (H v - E v)) 0 := by
          congr 1
          funext v
          ring
      _ = _ := addIdentity_424 isOpen_ball (mem_ball_self (by norm_num)) detFinThree_13.differentiableOn argumentInProof l
  set τ := C1 * ‖q0‖ * ‖x‖ with hτ
  have isPreconnectedInProof_12 : ∀ l, ‖ofRealIdentity_2 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l ≤ τ := by
    intro l
    refine JInvariantUnlikelyIntersections.A.diffContOnClInProof _ 0 (1 / 4) _ (by norm_num) ?_ hT l
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact argumentInProof.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨leCiSupBddAboveRangeLe, hls, hmax⟩ := Finset.exists_max_image (Finset.range (μ1 + 1))
    (fun l => ‖ofRealIdentity_2 l H 0‖ * (1 / 4 : ℝ) ^ l) ⟨0, by simp⟩
  set m := ‖ofRealIdentity_2 leCiSupBddAboveRangeLe H 0‖ * (1 / 4 : ℝ) ^ leCiSupBddAboveRangeLe with hm
  have hNormLeMul : ∀ l ≤ μ1, ‖ofRealIdentity_2 l E 0‖ * (1 / 4 : ℝ) ^ l ≤ m + τ := by
    intro l hl
    have h1 : ofRealIdentity_2 l E 0 = ofRealIdentity_2 l H 0 - ofRealIdentity_2 l (fun v => H v - E v) 0 := by
      rw [hsplit l]
      ring
    rw [h1]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ l := by positivity
    calc ‖ofRealIdentity_2 l H 0 - ofRealIdentity_2 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l
        ≤ (‖ofRealIdentity_2 l H 0‖ + ‖ofRealIdentity_2 l (fun v => H v - E v) 0‖) * (1 / 4) ^ l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp
      _ = ‖ofRealIdentity_2 l H 0‖ * (1 / 4) ^ l + ‖ofRealIdentity_2 l (fun v => H v - E v) 0‖ * (1 / 4) ^ l := by ring
      _ ≤ m + τ := add_le_add (hmax l (Finset.mem_range.2 (by omega))) (isPreconnectedInProof_12 l)
  have hmt : 0 ≤ m + τ := le_trans (by positivity) (hNormLeMul 0 (Nat.zero_le _))
  have hx2 : ‖x‖ ≤ realInProof_50 * 4 ^ μ1 * (m + τ) := by
    have h4 : ‖ofRealIdentity_2 l2Impl E 0‖ ≤ (m + τ) * 4 ^ μ1 := by
      have ha := hNormLeMul l2Impl hl2Impl
      have hpowImpl : (4 : ℝ) ^ l2Impl ≤ 4 ^ μ1 := pow_le_pow_right₀ (by norm_num) hl2Impl
      calc ‖ofRealIdentity_2 l2Impl E 0‖ = ‖ofRealIdentity_2 l2Impl E 0‖ * (1 / 4 : ℝ) ^ l2Impl * 4 ^ l2Impl := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (m + τ) * 4 ^ l2Impl := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (m + τ) * 4 ^ μ1 := mul_le_mul_of_nonneg_left hpowImpl hmt
    calc ‖x‖ ≤ realInProof_50 * ‖ofRealIdentity_2 l2Impl E 0‖ := hxb
      _ ≤ realInProof_50 * ((m + τ) * 4 ^ μ1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = realInProof_50 * 4 ^ μ1 * (m + τ) := by ring
  have hInrIdentity_2 : τ ≤ m := by
    have h1 : τ ≤ C1 * ‖q0‖ * (realInProof_50 * 4 ^ μ1 * (m + τ)) :=
      mul_le_mul_of_nonneg_left hx2 (mul_nonneg hMulNonnegIdentity_10 (norm_nonneg _))
    rw [abs_of_pos (by linarith : (0 : ℝ) < realInProof_50)] at hq2Impl
    have h3 : (C1 * ‖q0‖ * realInProof_50 * 4 ^ μ1) * (m + τ) ≤ 1 / 2 * (m + τ) :=
      mul_le_mul_of_nonneg_right hq2Impl hmt
    have h2 : C1 * ‖q0‖ * (realInProof_50 * 4 ^ μ1 * (m + τ)) = (C1 * ‖q0‖ * realInProof_50 * 4 ^ μ1) * (m + τ) := by ring
    linarith
  have hmpos : 0 < m := by
    by_contra hle
    have hle' : m ≤ 0 := not_lt.1 hle
    have hx0 : ‖x‖ ≤ 0 := le_trans hx2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by positivity)) (by linarith))
    exact hxneImpl (norm_le_zero_iff.1 hx0)
  have hNeInProof : ofRealIdentity_2 leCiSupBddAboveRangeLe H 0 ≠ 0 := by
    intro h0
    rw [hm, h0, norm_zero, zero_mul] at hmpos
    exact lt_irrefl _ hmpos
  have conjInProof_3 : DifferentiableOnBallCondition_3 μ1 (2 * realInProof_50 + 1) (1 / 4) H 0 := by
    refine ⟨by linarith, ?_, leCiSupBddAboveRangeLe, by simpa [Nat.lt_succ_iff] using hls, hNeInProof, fun t ht => ?_⟩
    · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact differentiableOnBall_4
    · have hEt : ‖E t‖ ≤ realInProof_50 * (m + τ) := by
        calc ‖E t‖ ≤ realInProof_50 * ‖ofRealIdentity_2 l1 E 0‖ * (1 / 4) ^ l1 := hLogEqBy_153 t ht
          _ = realInProof_50 * (‖ofRealIdentity_2 l1 E 0‖ * (1 / 4) ^ l1) := by ring
          _ ≤ realInProof_50 * (m + τ) := mul_le_mul_of_nonneg_left (hNormLeMul l1 hl1Impl) (by linarith)
      have hsum : ‖H t‖ ≤ ‖E t‖ + ‖H t - E t‖ := by
        calc ‖H t‖ = ‖E t + (H t - E t)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h3 : realInProof_50 * (m + τ) ≤ realInProof_50 * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 := hT t ht
      calc ‖H t‖ ≤ (2 * realInProof_50 + 1) * m := by nlinarith
        _ = (2 * realInProof_50 + 1) * ‖ofRealIdentity_2 leCiSupBddAboveRangeLe H 0‖ * (1 / 4) ^ leCiSupBddAboveRangeLe := by rw [hm]; ring
  exact unfoldIteratedDerivCompConstAdd conjInProof_3

end JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

namespace JInvariantUnlikelyIntersections.A

open Complex Metric JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

theorem differentiableDifferentiableOn : JInvariantUnlikelyIntersections.A.DifferentiableOnBallCondition_5 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := sumLeRange_2 g hg
  obtain ⟨μ1, realInProof_50, hB⟩ := JInvariantUnlikelyIntersections.A.submodulePushNeg ((δ + 1) * (K + 1)) (coeffEqSign δ K) {v : ℂ | -1 < v.im} {0}
    (1 / 4) isOpenStrictBound_4 isConnectedStrictBound (fun i => (differentiableInProof_8 δ K i).differentiableOn) isCompact_singleton
    (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ballInclusionInProof_3) (linearIndependentGt_8 δ K)
  set Q : ℝ := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with hcomapImpl
  set D : ℝ := 4 * Q + 2 * C1 * |realInProof_50| * 4 ^ μ1 + 1 with hD
  have hFinProdFinEquiv : 0 ≤ K0 := by linarith
  have hMulNonnegIdentity_10 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two hFinProdFinEquiv)
    (by positivity))
  have hAevalGtElim : 0 < Q := Real.exp_pos _
  have hX : 0 ≤ 2 * C1 * |realInProof_50| * 4 ^ μ1 := by positivity
  have hNNRealIdentity : 0 < D := by linarith
  set r1 : ℝ := D⁻¹ with hr1
  have hInvPosIdentity_9 : 0 < r1 := inv_pos.2 hNNRealIdentity
  set S : ℝ := -Real.log r1 / (2 * Real.pi) with hSdef
  obtain ⟨μ2, hPowEqMulLeMulLeft, hC⟩ := JInvariantUnlikelyIntersections.A.memBallSelfToFun ((δ + 1) * N) (hfam (δ := δ) g) HsInProof (CutOutInWeightContainsSpecial S) (1 / 4)
    JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2 isConnectedInProof (differentiableOnInProof_2 g hg) (isCompactInProof_3 S) (by norm_num) (by norm_num)
    (fun ζ hζ => ballInclusionInProof_2 S hζ)
  refine ⟨max μ1 μ2, max (2 * realInProof_50 + 1) hPowEqMulLeMulLeft, fun w hw ζ hζ => ?_⟩
  obtain ⟨hAbsReLeNormIdentity_2, hAbsReLeNormIdentity, himImpl⟩ := hζ
  by_cases finsuppSingle_53 : ‖eeImpl ζ‖ ≤ r1
  · have coeffCondition_101 : ‖eeImpl ζ‖ * D ≤ 1 := by
      calc ‖eeImpl ζ‖ * D ≤ r1 * D := mul_le_mul_of_nonneg_right finsuppSingle_53 hNNRealIdentity.le
        _ = 1 := inv_mul_cancel₀ hNNRealIdentity.ne'
    have hn := norm_nonneg (eeImpl ζ)
    have hq1Impl : Real.exp 2 * ‖eeImpl ζ‖ ≤ 1 / 4 := by
      have : ‖eeImpl ζ‖ * (4 * Q) ≤ ‖eeImpl ζ‖ * D := mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ]
      linarith
    have hq2Impl : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖eeImpl ζ‖ * |realInProof_50| * 4 ^ μ1 ≤ 1 / 2 := by
      have : ‖eeImpl ζ‖ * (2 * C1 * |realInProof_50| * 4 ^ μ1) ≤ ‖eeImpl ζ‖ * D :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ, ← hcomapImpl]
      nlinarith
    exact JInvariantUnlikelyIntersections.A.leTransDistNonneg _ _ _ _ _ _ _
      (hwExp g hg K K0 hK0 hS μ1 realInProof_50 hB w hw ζ himImpl hq1Impl hq2Impl) (le_max_left _ _)
      (le_max_left _ _)
  · have hlt : r1 < Real.exp (-2 * Real.pi * ζ.im) := by
      rw [← JInvariantUnlikelyIntersections.normEqExp]
      exact lt_of_not_ge finsuppSingle_53
    have differentiableOnEqExp : Real.log r1 < -2 * Real.pi * ζ.im := by
      have := Real.log_lt_log hInvPosIdentity_9 hlt
      rwa [Real.log_exp] at this
    have hpi := Real.pi_pos
    have hK : ζ ∈ CutOutInWeightContainsSpecial S := by
      refine ⟨hAbsReLeNormIdentity_2, hAbsReLeNormIdentity, himImpl, ?_⟩
      rw [hSdef, le_div_iff₀ (by positivity)]
      linarith
    have hw' : ∃ u ∈ HsInProof, ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        hfam (δ := δ) g p u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := hw
      exact ⟨u, hu, by rwa [finProdFinEquivInProof_6]⟩
    have h := hC _ hw' ζ hK
    simp only [finProdFinEquivInProof_6] at h
    exact JInvariantUnlikelyIntersections.A.leTransDistNonneg _ _ _ _ _ _ _ h (le_max_right _ _) (le_max_right _ _)

end JInvariantUnlikelyIntersections.A
