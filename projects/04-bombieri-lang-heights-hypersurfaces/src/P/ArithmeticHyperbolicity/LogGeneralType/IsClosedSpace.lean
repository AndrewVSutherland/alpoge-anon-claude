import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.ContinuousOnLeB

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

private lemma normLeDetIdentity (v : Space N) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have h0 : 0 ≤ detIdentity v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvImpl : ‖v‖ ≤ Real.sqrt (detIdentity v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvImpl 2
    _ = detIdentity v := Real.sq_sqrt h0

private lemma detIdentityLeCard_2 (v : Space N) : detIdentity v ≤ N * ‖v‖ ^ 2 := by
  calc detIdentity v ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma valueNonneg_9 (v : Space N) : 0 ≤ detIdentity v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normIdentity_3 (c : ℂ) (v : Space N) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma arithmeticHyperbolicEq (y V : Space N) (c : ℂ) : measurableEqCons y (c • V) = ‖c‖ ^ 2 * measurableEqCons y V := by
  simp only [measurableEqCons, normIdentity_3, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma rLtBall (hD : SpaceIooCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} {x : Space N} {ε : ℝ} {X : ℂ → Space N} (hφ : ContDiffOnCondition φ) (hε : 0 < ε)
    (hX : C.MvPolynomialCondition_5 δ φ ε x X) :
    ∃ K, 0 ≤ K ∧ ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      ballDetIdentity X - ∫ z in ball (0 : ℂ) r, detIdentity (deriv X z) / detIdentity (X z) ≤ K * (1 - r) := by
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  set f := measurableEqCons (X 0) (deriv X 0) with hf
  refine ⟨2 * (|f| + |b * ballDetIdentity X|) / ε, by positivity, fun r hr1 hr2Impl => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hadm, residueEqZero_2, hch⟩ := hb x X hX.1 r ⟨hr0, hr2Impl⟩
  have hg := hX.2 _ hadm
  have cardInProof_132 : DifferentiableAt ℂ X 0 :=
    hX.1.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hderImpl : deriv (fun z => X (r * z)) 0 = (r : ℂ) • deriv X 0 := by
    have hh : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have hClosedBallMembership : HasDerivAt X (deriv X 0) ((fun z : ℂ => (r : ℂ) * z) 0) := by
      simpa using cardInProof_132.hasDerivAt
    exact (hClosedBallMembership.scomp (0 : ℂ) hh).deriv
  simp only [ConeSpaceToConeEqnData.mvPolynomialInProof_4, mul_zero, hderImpl, arithmeticHyperbolicEq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    residueEqZero_2] at hg
  rw [← hf] at hg
  have hLogNonneg : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr0.le hr2Impl.le)
  have differentiableOnEqExp : -Real.log r ≤ 2 * (1 - r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have h3 : 0 < r⁻¹ := inv_pos.2 hr0
    nlinarith
  have h1 : (1 - r ^ 2) * f ≤ (1 - r ^ 2) * |f| :=
    mul_le_mul_of_nonneg_left (le_abs_self f) (by nlinarith)
  have h2 : (1 - r ^ 2) * |f| ≤ 2 * (1 - r) * |f| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg f)
  have h3 : C.ballLog δ φ (fun z => X (r * z)) - C.ballLog δ φ X ≤ b * ballDetIdentity X * (-Real.log r) := by
    have := neg_abs_le (C.ballLog δ φ X - C.ballLog δ φ fun z => X (r * z))
    linarith
  have h4 : b * ballDetIdentity X * (-Real.log r) ≤ |b * ballDetIdentity X| * (2 * (1 - r)) :=
    mul_le_mul (le_abs_self _) differentiableOnEqExp hLogNonneg (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith

private lemma ballLeNorm (hE : SpaceDifferentiableOnCondition) (hD : SpaceIooCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} {x : Space N} {ε : ℝ} {X : ℂ → Space N} (hφ : ContDiffOnCondition φ) (hε : 0 < ε)
    (hX : C.MvPolynomialCondition_5 δ φ ε x X) :
    ∃ M, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := rLtBall hD hφ hε hX
  set e : ℂ → ℝ := fun z => detIdentity (deriv X z) / detIdentity (X z) with he
  have hBallIdentity_2 : ballDetIdentity X = ∫ z in ball (0 : ℂ) 1, e z := rfl
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  have hNeInProof : ∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1.1.2 z hz).1.1
  have hint : IntegrableOn e (ball 0 1) := hX.1.2.2
  have he0 : ∀ z, 0 ≤ e z := fun z => div_nonneg (valueNonneg_9 _) (valueNonneg_9 _)
  obtain ⟨b', hb'⟩ := hE N (ballDetIdentity X)
  have hLamEqZero : ∀ a : ℂ, 2 / 3 ≤ ‖a‖ → ‖a‖ < 1 → e a * (1 - ‖a‖) ≤ 6 * |b'| * K := by
    intro a ha1Impl ha2Impl
    set s := (1 - ‖a‖) / 2 with hs_defImpl
    set r := (3 * ‖a‖ - 1) / 2 with aevalCoeff_6
    have hs : 0 < s := by linarith
    have hsub : ball a s ⊆ ball 0 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_sub_norm_le z a
      linarith
    have hsub2 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hdisj : Disjoint (ball a s) (ball (0 : ℂ) r) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hz'
      have h := norm_sub_norm_le a z
      rw [norm_sub_rev] at h
      linarith
    have hI : ∫ z in ball a s, e z ≤ ballDetIdentity X - ∫ z in ball (0 : ℂ) r, e z := by
      have hu := setIntegral_union hdisj measurableSet_ball (hint.mono_set hsub) (hint.mono_set hsub2)
      have hm : ∫ z in ball a s ∪ ball 0 r, e z ≤ ∫ z in ball (0 : ℂ) 1, e z :=
        setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z)
          (union_subset hsub hsub2).eventuallyLE
      rw [hBallIdentity_2]
      linarith
    have hIE : ∫ z in ball a s, e z ≤ ballDetIdentity X := by
      rw [hBallIdentity_2]
      exact setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z) hsub.eventuallyLE
    have algebraMapInProof_155 := hb' X a s hs (hd.mono hsub) (fun z hz => hNeInProof z (hsub hz)) (hint.mono_set hsub) hIE
    have hT := hK r (by linarith) (by linarith)
    have hI0 : 0 ≤ ∫ z in ball a s, e z := setIntegral_nonneg measurableSet_ball fun z _ => he0 z
    have h5 : b' * ∫ z in ball a s, e z ≤ |b'| * ∫ z in ball a s, e z :=
      mul_le_mul_of_nonneg_right (le_abs_self b') hI0
    have h6Impl : |b'| * ∫ z in ball a s, e z ≤ |b'| * (K * (1 - r)) :=
      mul_le_mul_of_nonneg_left (hI.trans hT) (abs_nonneg _)
    have h7 : s * (s * e a) ≤ s * (3 * |b'| * K) := by
      have h8Impl : 1 - r = 3 * s := by linarith
      rw [h8Impl] at h6Impl
      linarith
    have h9Impl := le_of_mul_le_mul_left h7 hs
    have h10Impl : e a * (1 - ‖a‖) = 2 * (s * e a) := by rw [hs_defImpl]; ring
    linarith
  have hcpt : IsCompact (closedBall (0 : ℂ) (2 / 3)) := isCompact_closedBall _ _
  have hsub3 : closedBall (0 : ℂ) (2 / 3) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdc : ContinuousOn (deriv X) (ball 0 1) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨D, hD⟩ := hcpt.exists_bound_of_continuousOn (hdc.mono hsub3)
  obtain ⟨z0, hz0Impl, hminImpl⟩ := hcpt.exists_isMinOn (nonempty_closedBall.2 (by norm_num))
    (continuous_norm.comp_continuousOn (hd.continuousOn.mono hsub3))
  have hm : 0 < ‖X z0‖ := norm_pos_iff.2 (hNeInProof z0 (hsub3 hz0Impl))
  refine ⟨max (6 * |b'| * K * N) (D ^ 2 / ‖X z0‖ ^ 2), fun a ha => ?_⟩
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  by_cases ha1Impl : 2 / 3 ≤ ‖a‖
  · have h1 := hLamEqZero a ha1Impl ha'
    have hpos : 0 < detIdentity (X a) :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 (hNeInProof a ha); positivity) (normLeDetIdentity _)
    have hq : detIdentity (deriv X a) = e a * detIdentity (X a) := (div_mul_cancel₀ _ hpos.ne').symm
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ detIdentity (deriv X a) * (1 - ‖a‖) :=
          mul_le_mul_of_nonneg_right (normLeDetIdentity _) (by linarith)
      _ = (e a * (1 - ‖a‖)) * detIdentity (X a) := by rw [hq]; ring
      _ ≤ (6 * |b'| * K) * (N * ‖X a‖ ^ 2) :=
          mul_le_mul h1 (detIdentityLeCard_2 _) hpos.le (by positivity)
      _ = (6 * |b'| * K * N) * ‖X a‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have matrixIdentity_56 : a ∈ closedBall (0 : ℂ) (2 / 3) := mem_closedBall_zero_iff.2 (by linarith)
    have hDa := hD a matrixIdentity_56
    have charZeroSubEqZero : ‖X z0‖ ≤ ‖X a‖ := isMinOn_iff.1 hminImpl a matrixIdentity_56
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ D ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hDa 2) (by linarith [norm_nonneg a]) (by linarith)
            (sq_nonneg _)
      _ = D ^ 2 / ‖X z0‖ ^ 2 * ‖X z0‖ ^ 2 := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
      _ ≤ D ^ 2 / ‖X z0‖ ^ 2 * ‖X a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le charZeroSubEqZero 2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem isClosedSpace : LiftRegularCondition := by
  intro _ hE hD N n C δ φ x ε X hφ hε hX
  obtain ⟨M, hM⟩ := ballLeNorm hE hD hφ hε hX
  have hS : IsClosed {y : Space N | ∀ j, MvPolynomial.eval y (C.eqn j) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  obtain ⟨Y, hLocGt, hYX, hRangeIffAeval, B, hB⟩ := Arithmetic.Hyperbolic.GronwallBoundNormLeGronwallBoundOfTheory.continuousOnLeB hS hd
    (fun z hz => (hX.1.1.2 z hz).1.2) (hX.1.1.2 0 (mem_ball_self one_pos)).1.1 hM
  have differentiableOnBall_3 : DifferentiableOn ℂ Y (ball 0 1) := hd.congr fun z hz => hYX hz
  refine ⟨Y, ⟨hLocGt, differentiableOnBall_3, ?_⟩, hYX, fun z hz => ⟨(hRangeIffAeval z hz).2, (hRangeIffAeval z hz).1⟩⟩
  have hderImpl : EqOn (deriv Y) (deriv X) (ball 0 1) := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hYX).deriv_eq
  refine (hX.1.2.2.const_mul ((N : ℝ) * B ^ 2)).mono'
    (((differentiableOnBall_3.analyticOnNhd isOpen_ball).deriv.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  have hValueEqZero_22 : X z ≠ 0 := (hX.1.1.2 z hz).1.1
  have hpos : 0 < detIdentity (X z) := lt_of_lt_of_le (by positivity) (normLeDetIdentity (X z))
  have hXB : ‖X z‖ ≤ B := hYX hz ▸ hB z (ball_subset_closedBall hz)
  rw [hderImpl hz, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖deriv X z‖ ^ 2 ≤ detIdentity (deriv X z) := normLeDetIdentity _
    _ = detIdentity (deriv X z) / detIdentity (X z) * detIdentity (X z) := by field_simp
    _ ≤ detIdentity (deriv X z) / detIdentity (X z) * (N * B ^ 2) :=
        mul_le_mul_of_nonneg_left ((detIdentityLeCard_2 _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hXB 2) (Nat.cast_nonneg _)))
          (div_nonneg (valueNonneg_9 _) hpos.le)
    _ = N * B ^ 2 * (detIdentity (deriv X z) / detIdentity (X z)) := mul_comm _ _

end Arithmetic.Hyperbolic.Log
