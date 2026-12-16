import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

private lemma detIdentityNonneg (v : Space N) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma arithmeticHyperbolic_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : AnalyticOnNhdClosedBallCondition T f) (hT : T ≤ T') : AnalyticOnNhdClosedBallCondition T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

private lemma arithmeticHyperbolic_11 (C : Pair N n) {T T' : ℝ} {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R}
    {L : ℂ → Fin (n + 1) → Space C.P} (h : C.ClosedBallPtsCondition T X c L) (hT : T ≤ T') : C.ClosedBallPtsCondition T' X c L :=
  ⟨h.1, arithmeticHyperbolic_2 h.2.1 hT, arithmeticHyperbolic_2 h.2.2.1 hT, arithmeticHyperbolic_2 h.2.2.2 hT⟩

private lemma arithmeticHyperbolic_4 (C : Cone N n) {T T' : ℝ} {X : ℂ → Space N} {B : ℂ → Fin n → Space N}
    {L : ℂ → Fin (n + 1) → Space N} (h : C.EqnCondition_2 T X B L) (hT : T ≤ T') : C.EqnCondition_2 T' X B L :=
  ⟨h.1, arithmeticHyperbolic_2 h.2.1 hT, arithmeticHyperbolic_2 h.2.2.1 hT, arithmeticHyperbolic_2 h.2.2.2 hT⟩

private lemma derivIdentity_2 {f g : ℂ → Space N} (h : EqOn f g (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

private lemma setIntegralCongrFunMeasurableSetEq {f g : ℂ → Space N} (h : EqOn f g (ball 0 1)) : ballDetIdentity f = ballDetIdentity g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [derivIdentity_2 h hz, h hz]

private lemma setIntegralCongrFunMeasurableSetEq_2 (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) {f g : ℂ → Space N}
    (h : EqOn f g (ball 0 1)) : C.ballLog δ φ f = C.ballLog δ φ g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [derivIdentity_2 h hz, h hz]

private lemma mvPolynomialIdentity_132 (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (ε : ℝ) {f g : ℂ → Space N}
    (h : EqOn f g (ball 0 1)) : C.mvPolynomialInProof_4 δ φ ε f = C.mvPolynomialInProof_4 δ φ ε g := by
  unfold ConeSpaceToConeEqnData.mvPolynomialInProof_4
  rw [h (mem_ball_self one_pos), derivIdentity_2 h (mem_ball_self one_pos),
    setIntegralCongrFunMeasurableSetEq_2 C δ φ h, setIntegralCongrFunMeasurableSetEq h]

private lemma memBallSelfOnePos (C : ConeSpaceToConeEqnData N n) {x : Space N} {f g : ℂ → Space N}
    (h : EqOn f g (ball 0 1)) (hf : C.NatAbsMinCondition x f) : C.NatAbsMinCondition x g := by
  obtain ⟨⟨hd, hp⟩, ⟨c, hc⟩, hi⟩ := hf
  refine ⟨⟨hd.congr fun z hz => (h hz).symm, fun z hz => ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rw [← h hz]
    exact hp z hz
  · rw [← h (mem_ball_self one_pos)]
    exact hc
  · refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    dsimp only
    rw [derivIdentity_2 h hz, h hz]

private lemma normIdentity_11 (y V : Space N) (c : ℂ) : measurableEqCons y (c • V) = ‖c‖ ^ 2 * measurableEqCons y V := by
  have h1 : detIdentity (c • V) = ‖c‖ ^ 2 * detIdentity V := by
    simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [measurableEqCons, h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma ballBound_5 {X : ℂ → Space N}
    (hi : IntegrableOn (fun z => detIdentity (deriv X z) / detIdentity (X z)) (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, detIdentity (deriv X z) / detIdentity (X z) ≤ ballDetIdentity X :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => div_nonneg (detIdentityNonneg _) (detIdentityNonneg _))
    (ae_of_all _ (ball_subset_ball hr))

private lemma valueNonneg_145 (X : ℂ → Space N) : 0 ≤ ballDetIdentity X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (detIdentityNonneg _) (detIdentityNonneg _)

private lemma logLtM (a c m : ℝ) (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) * a + c * (-Real.log r) < m := by
  have hc : ContinuousAt (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) 1 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero).neg)
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr'⟩ := (h1.and (ht.eventually (eventually_lt_nhds hm))).exists
  exact ⟨r, hr, hr'⟩

theorem leOfForallPosLeAdd : RegularCondition_3 := by
  intro _ hClosedBallCons toPairInProof initInProof_2 sumElimInProof_5 updateInProof_19 midInProof_2 N n C δ φ x D v hδ hsup hx hD hL hV
  have hinv : ContDiffOnCondition φ := hsup.1
  obtain ⟨A, hA⟩ := midInProof_2 N n C δ φ hδ hsup
  obtain ⟨b, hb⟩ := toPairInProof N n C δ φ hinv
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη₁ : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, X, hHchar, rankOneInProof, hchar⟩ :=
    sumElimInProof_5 N n C δ φ x D hinv hx hD hL (η / 3 / (|A| + 1)) (by positivity)
  obtain ⟨Y, hToPair_5, hYX, hBallMembership_10⟩ := updateInProof_19 N n C δ φ x ε X hinv hε hHchar
  have hXY : EqOn X Y (ball 0 1) := hYX.symm
  have hOneSmulIdentity : C.NatAbsMinCondition x Y := memBallSelfOnePos C hXY hHchar.1
  have hSubmoduleDistinct : ballDetIdentity Y = ballDetIdentity X := (setIntegralCongrFunMeasurableSetEq hXY).symm
  have hAddEqAbsNonneg : C.ballLog δ φ Y = C.ballLog δ φ X := (setIntegralCongrFunMeasurableSetEq_2 C δ φ hXY).symm
  have evalAlgebraMapInProof_5 : C.mvPolynomialInProof_4 δ φ ε Y = C.mvPolynomialInProof_4 δ φ ε X := (mvPolynomialIdentity_132 C δ φ ε hXY).symm
  obtain ⟨T₁, hT₁⟩ := initInProof_2 N n C.toPair Y hToPair_5 hBallMembership_10
  obtain ⟨T₂, hT₂⟩ := hClosedBallCons N n C.toPair.toCone Y hToPair_5 hBallMembership_10
  obtain ⟨θ, hθ, hIcoMembership⟩ := hA (max T₁ T₂) ε hε (η / 3) hη₁
  obtain ⟨r, hr, finsuppSingle_53⟩ :=
    logLtM |measurableEqCons (Y 0) (deriv Y 0)| (|b| * ballDetIdentity Y) (min θ (η / 3)) (lt_min hθ hη₁)
  obtain ⟨c, L, hAlgebraMapLeT⟩ := hT₁ r hr
  obtain ⟨B, M, hMBound_8⟩ := hT₂ r hr
  have hToPairIdentity_2 := arithmeticHyperbolic_11 C.toPair hAlgebraMapLeT (le_max_left T₁ T₂)
  have hToPairIdentity_4 := arithmeticHyperbolic_4 C.toPair.toCone hMBound_8 (le_max_right T₁ T₂)
  obtain ⟨hadm, hIntegralIdentity, hDifferentiableOnEqBy_2⟩ := hb x Y hOneSmulIdentity r hr
  have hE0 : 0 ≤ ballDetIdentity Y := valueNonneg_145 Y
  have hMulEqJ : ballDetIdentity (fun z => Y (r * z)) ≤ ballDetIdentity Y := by
    rw [hIntegralIdentity]
    exact ballBound_5 hOneSmulIdentity.2.2 hr.2.le
  have hMulEqValueNonneg : 0 ≤ ballDetIdentity (fun z => Y (r * z)) := valueNonneg_145 _
  have differentiableOnEqExp : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcd : |C.ballLog δ φ Y - C.ballLog δ φ (fun z => Y (r * z))| ≤
      |b| * ballDetIdentity Y * (-Real.log r) :=
    hDifferentiableOnEqBy_2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) hE0) differentiableOnEqExp)
  have hderImpl : deriv (fun z => Y (r * z)) 0 = (r : ℂ) • deriv Y 0 := by
    rw [deriv_comp_mul_left, mul_zero]
  have hr2Impl : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgr : C.mvPolynomialInProof_4 δ φ ε (fun z => Y (r * z)) = r ^ 2 * measurableEqCons (Y 0) (deriv Y 0) -
      C.ballLog δ φ (fun z => Y (r * z)) - ε * ballDetIdentity (fun z => Y (r * z)) := by
    simp only [ConeSpaceToConeEqnData.mvPolynomialInProof_4, hderImpl, normIdentity_11, hr2Impl, mul_zero]
  have hMulMemDep : C.mvPolynomialInProof_4 δ φ ε Y = measurableEqCons (Y 0) (deriv Y 0) - C.ballLog δ φ Y - ε * ballDetIdentity Y := rfl
  have hf1 := mul_le_mul_of_nonneg_left (le_abs_self (measurableEqCons (Y 0) (deriv Y 0))) h1r
  have hf2 := mul_nonneg h1r (abs_nonneg (measurableEqCons (Y 0) (deriv Y 0)))
  have hc1 := neg_abs_le (C.ballLog δ φ Y - C.ballLog δ φ (fun z => Y (r * z)))
  have hc2Impl := le_abs_self (C.ballLog δ φ Y - C.ballLog δ φ (fun z => Y (r * z)))
  have he1 := mul_le_mul_of_nonneg_left hMulEqJ hε.le
  have hm1 := min_le_left θ (η / 3)
  have hm2Impl := min_le_right θ (η / 3)
  have hEMembership := mul_nonneg (mul_nonneg (abs_nonneg b) hE0) differentiableOnEqExp
  have valuationAlgebraMap_5 : ∀ Z, C.NatAbsMinCondition x Z → C.mvPolynomialInProof_4 δ φ ε Z ≤ C.mvPolynomialInProof_4 δ φ ε (fun z => Y (r * z)) + θ := by
    intro Z hZImpl
    have := hHchar.2 Z hZImpl
    linarith
  have hsvImpl := hIcoMembership x (fun z => Y (r * z)) c L B M v hToPairIdentity_2 hToPairIdentity_4 hadm hV valuationAlgebraMap_5
  have hw : ε * (1 + ballDetIdentity (fun z => Y (r * z))) ≤ η / 3 / (|A| + 1) := by
    rw [hSubmoduleDistinct] at hMulEqJ
    nlinarith
  have hA1 : A * (ε * (1 + ballDetIdentity (fun z => Y (r * z)))) ≤ |A| * (ε * (1 + ballDetIdentity (fun z => Y (r * z)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hε.le (by linarith))
  have hA2 := mul_le_mul_of_nonneg_left hw (abs_nonneg A)
  have hA3 : |A| * (η / 3 / (|A| + 1)) ≤ η / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  have hAε : A * ε * (1 + ballDetIdentity (fun z => Y (r * z))) = A * (ε * (1 + ballDetIdentity (fun z => Y (r * z)))) := by ring
  linarith

end Arithmetic.Hyperbolic.Log
