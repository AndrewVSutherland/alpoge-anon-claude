import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.CircleAverageFunAddCircleAverageTheory_2

variable {N n : ℕ}

private lemma normIdentity_3 (c : ℂ) (v : Space N) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma detIdentityNonneg (v : Space N) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma detIdentityNeZero {v : Space N} (hvImpl : v ≠ 0) : detIdentity v ≠ 0 := by
  intro h
  apply hvImpl
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i (Finset.mem_univ i)
  simpa using this

private lemma continuousDetIdentity : Continuous (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  fun_prop

private lemma spaceGt {P : ℕ} : Continuous (fun B : Fin (n + 1) → Space P => cardEqT B) := by
  unfold cardEqT
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private lemma unfoldSetIntegralCongrFunGt (hF : SpaceContinuousOnCondition) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ)
    (hφ : ContDiffOnCondition φ) (X : ℂ → Space N) (hX : C.toPair.DifferentiableOnBallCondition X) (c : ℂ) (hc : c ≠ 0) :
    C.ballLog δ φ (fun z => c • X z) = C.ballLog δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  unfold ConeSpaceToConeEqnData.ballLog
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have hd : DifferentiableAt ℂ X z := hX.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h := ((hb (X z) (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc
  simp only [zero_smul, add_zero] at h
  have hderImpl : deriv (fun z => c • X z) z = c • deriv X z := (hd.hasDerivAt.const_smul c).deriv
  simp only [hderImpl, h]

private lemma cDistinct_6 (hP : PairPtsCondition) (C : ConeSpaceToConeEqnData N n) (x : Space N) (X : ℂ → Space N)
    (hX : C.NatAbsMinCondition x X) : ∃ c : ℂ, c ≠ 0 ∧ C.NatAbsMinCondition x (fun z => c • X z) ∧ c • X 0 = x := by
  obtain ⟨hdisc, ⟨c0, hc0⟩, hint⟩ := hX
  have hClosedBallMembership : X 0 ∈ C.valuationBound_6 := hdisc.2 0 (mem_ball_self one_pos)
  have hCoeffEqPosOfNeZero : c0 ≠ 0 := by
    rintro rfl
    exact hClosedBallMembership.1.1 (by simpa using hc0)
  have hcx : c0⁻¹ • X 0 = x := by rw [hc0, smul_smul, inv_mul_cancel₀ hCoeffEqPosOfNeZero, one_smul]
  refine ⟨c0⁻¹, inv_ne_zero hCoeffEqPosOfNeZero, ⟨⟨hdisc.1.const_smul c0⁻¹, fun z hz => ?_⟩, ⟨1, by rw [one_smul]; exact hcx⟩, ?_⟩,
    hcx⟩
  · exact ((hP N n C.toPair (X z) (hdisc.2 z hz).1).2.2.1 (hdisc.2 z hz)).1 c0⁻¹ (inv_ne_zero hCoeffEqPosOfNeZero)
  · refine hint.congr_fun (fun z hz => ?_) measurableSet_ball
    have hd : DifferentiableAt ℂ X z := hdisc.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have hderImpl : deriv (fun z => c0⁻¹ • X z) z = c0⁻¹ • deriv X z := (hd.hasDerivAt.const_smul c0⁻¹).deriv
    simp only [hderImpl, normIdentity_3]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hCoeffEqPosOfNeZero)))]

private lemma mulGt_67 (X : ℂ → Space N) (hX : DifferentiableOn ℂ X (ball 0 1)) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1) : ContinuousOnClosedBallCondition (fun z => X (r * z)) := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (ball (0 : ℂ) r⁻¹) (ball 0 1) := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1] at hz ⊢
    calc r * ‖z‖ < r * r⁻¹ := by gcongr; exact hr.1
      _ = 1 := mul_inv_cancel₀ hr.1.ne'
  have hd : DifferentiableOn ℂ (fun z => X (r * z)) (ball 0 r⁻¹) :=
    hX.comp (differentiableOn_id.const_mul _) hmaps
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 r⁻¹ := closedBall_subset_ball ((one_lt_inv₀ hr.1).2 hr.2)
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have hdd : DifferentiableOn ℂ (deriv fun z => X (r * z)) (ball 0 r⁻¹) := hd.deriv isOpen_ball
  have hc : ContinuousOn (fun z => ‖deriv (fun z => X (r * z)) z‖ ^ 2) (closedBall 0 1) :=
    ((hdd.continuousOn.mono hsub).norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma linearIndependentInProof_2 {P m : ℕ} (v L : Fin m → Space P)
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma continuousGt_4 (C : Pair N n) :
    Continuous fun p : Space N × (Fin n → Space C.R) => C.finrankEqLogHeight p.1 p.2 := by
  refine continuous_pi fun a => ?_
  induction a using Fin.cases with
  | zero =>
    simp only [Pair.finrankEqLogHeight, Fin.cons_zero]
    exact continuous_pi fun b => (MvPolynomial.continuous_eval _).comp continuous_fst
  | succ j =>
    simp only [Pair.finrankEqLogHeight, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [sumEqRange]
    have he : ∀ q : MvPolynomial (Fin N) ℂ, Continuous fun y : Space N => MvPolynomial.eval y q :=
      fun q => MvPolynomial.continuous_eval q
    have hc : ∀ i, Continuous fun p : Space N × (Fin n → Space C.R) => p.2 j i := fun i =>
      (continuous_apply i).comp ((continuous_apply j).comp continuous_snd)
    exact continuous_finsetSum _ fun i _ => (hc i).mul ((he _).comp continuous_fst)

private lemma continuousOnGt (hG : DepLamAllDepData) (C : Pair N n) (δ : ℝ) (ψ : Space N → ℝ)
    (hψ : ContinuousOn ψ {0}ᶜ) (W : ℂ → Space N) (c : ℂ → Fin n → Space C.R) (s : Set ℂ)
    (hW : ContinuousOn W s) (hc : ContinuousOn c s) (hb : ∀ z ∈ s, C.BijectiveOfRealCondition (W z) (c z)) :
    ContinuousOn (fun z => C.logDetIdentity δ ψ (W z) (c z)) s := by
  have hpos : ∀ z ∈ s, cardEqT (C.finrankEqLogHeight (W z) (c z)) ≠ 0 := fun z hz =>
    (((hG C.P (n + 1)).1 (C.finrankEqLogHeight (W z) (c z))).2.1.2 (hb z hz).2).ne'
  have hNeInProof : ∀ z ∈ s, W z ≠ 0 := fun z hz => (hb z hz).1.1
  have hvImpl : ContinuousOn (fun z => C.finrankEqLogHeight (W z) (c z)) s :=
    (continuousGt_4 C).comp_continuousOn (s := s) (f := fun z => (W z, c z)) (hW.prodMk hc)
  unfold Pair.logDetIdentity
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact continuousOn_const.mul ((spaceGt.comp_continuousOn hvImpl).log hpos)
  · exact continuousOn_const.mul
      ((continuousDetIdentity.comp_continuousOn hW).log fun z hz => detIdentityNeZero (hNeInProof z hz))
  · exact hψ.comp hW fun z hz => hNeInProof z hz

theorem existsHXCDistinct (hG : DepLamAllDepData) (hP : PairPtsCondition) (hF : SpaceContinuousOnCondition)
    (hD : SpaceIooCondition) (hT : PairSpaceCondition_3) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (hφ : ContDiffOnCondition φ)
    (x : Space N) (hL : C.toPair.SpaceAnalyticOnNhdCondition δ x) :
    ∃ A, ∀ X, C.NatAbsMinCondition x X → -A ≤ C.ballLog δ φ X := by
  obtain ⟨A0Impl, hA0Impl⟩ := hL
  have hSubmoduleLeM := hF N n C δ φ hφ
  obtain ⟨hPowBound_110, hHbIdentity⟩ := hSubmoduleLeM.2.1
  obtain ⟨derivOfComplex, algebraMapInProof_157⟩ := hD N n C δ φ hφ
  refine ⟨A0Impl + 2 * hPowBound_110, fun X hX => ?_⟩
  obtain ⟨c, hc, hX', hc0⟩ := cDistinct_6 hP C x X hX
  rw [← unfoldSetIntegralCongrFunGt hF C δ φ hφ X hX.1 c hc]
  set Y : ℂ → Space N := fun z => c • X z with hAlgebraMapEqAeval
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, -(A0Impl + 2 * hPowBound_110) ≤ C.ballLog δ φ (fun z => Y (↑(r * r) * z)) := by
    intro r hr
    have hMem_26 := mulGt_67 Y hX'.1.1 r hr
    have hPtsEqBy : ∀ z ∈ closedBall (0 : ℂ) 1, Y (↑r * z) ∈ C.pts := by
      intro z hz
      refine (hX'.1.2 _ ?_).1
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      simp only [mem_closedBall, dist_zero_right] at hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    obtain ⟨T, hT'⟩ := hT N n C.toPair _ hMem_26 hPtsEqBy
    obtain ⟨cbImpl, L, distCone⟩ := hT' r hr
    have hfunImpl : (fun z : ℂ => Y (↑(r * r) * z)) = fun z => (fun z => Y (↑r * z)) (↑r * z) := by
      funext z
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [← hfunImpl] at distCone
    set W : ℂ → Space N := fun z => Y (↑(r * r) * z) with hWdef
    have hca : AnalyticOnNhd ℂ cbImpl (closedBall 0 1) := distCone.2.2.1.1
    have hWa : AnalyticOnNhd ℂ W (closedBall 0 1) := distCone.2.1.1
    have hFrMembership : ∀ z ∈ closedBall (0 : ℂ) 1, C.BijectiveOfRealCondition (W z) (cbImpl z) := fun z hz =>
      ⟨(distCone.1 z hz).1, linearIndependentInProof_2 _ (L z) (distCone.1 z hz).2⟩
    have hPolynomialGtAlgebraMap : W 0 = x := by
      show Y (↑(r * r) * 0) = x
      rw [mul_zero]
      exact hc0
    have hlowImpl := hA0Impl W cbImpl hWa hca hPolynomialGtAlgebraMap hFrMembership
    have hchar := hSubmoduleLeM.2.2.2 W cbImpl hWa hca hFrMembership
    have hWcImpl : ContinuousOn W (closedBall 0 1) := hWa.continuousOn
    have hcc : ContinuousOn cbImpl (closedBall 0 1) := hca.continuousOn
    have hp0 : CircleIntegrable (fun z => C.logDetIdentity δ 0 (W z) (cbImpl z)) 0 1 :=
      ((continuousOnGt hG C.toPair δ 0 continuousOn_const W cbImpl _ hWcImpl hcc hFrMembership).mono
        sphere_subset_closedBall).circleIntegrable zero_le_one
    have hNeInProof : ∀ z ∈ closedBall (0 : ℂ) 1, W z ≠ 0 := fun z hz => (hFrMembership z hz).1.1
    have hφc : CircleIntegrable (fun z => φ (W z)) 0 1 :=
      ((hφ.1.continuousOn.comp hWcImpl fun z hz => hNeInProof z hz).mono sphere_subset_closedBall).circleIntegrable
        zero_le_one
    have hsplit : (fun z => C.logDetIdentity δ φ (W z) (cbImpl z)) = fun z => C.logDetIdentity δ 0 (W z) (cbImpl z) + φ (W z) := by
      funext z
      simp only [Pair.logDetIdentity, Pi.zero_apply, add_zero]
    have hAddIdentity_98 : C.logDetIdentity δ φ (W 0) (cbImpl 0) = C.logDetIdentity δ 0 (W 0) (cbImpl 0) + φ (W 0) := by
      simp only [Pair.logDetIdentity, Pi.zero_apply, add_zero]
    rw [hchar, hsplit, Real.circleAverage_fun_add hp0 hφc, hAddIdentity_98]
    have hCircleAverageEqBy : -hPowBound_110 ≤ Real.circleAverage (fun z => φ (W z)) 0 1 := by
      calc -hPowBound_110 = Real.circleAverage (fun _ => -hPowBound_110) 0 1 := (Real.circleAverage_const _ _ _).symm
        _ ≤ _ := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hφc fun z hz => ?_
          rw [abs_one] at hz
          exact (abs_le.1 (hHbIdentity (W z) (hFrMembership z (sphere_subset_closedBall hz)).1).1).1
    have hConstantCoeffEqZero : φ (W 0) ≤ hPowBound_110 := (abs_le.1 (hHbIdentity (W 0) (hFrMembership 0 (mem_closedBall_self zero_le_one)).1).1).2
    rw [hPolynomialGtAlgebraMap] at hConstantCoeffEqZero ⊢
    linarith
  have hE : 0 ≤ ballDetIdentity Y := setIntegral_nonneg measurableSet_ball fun z _ =>
    div_nonneg (detIdentityNonneg _) (detIdentityNonneg _)
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set K : ℝ := |derivOfComplex| * ballDetIdentity Y with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) hE
  set t : ℝ := θ / (2 * (K + 1)) with ht
  have htposImpl : 0 < t := div_pos hθ (by linarith)
  have h2t : 2 * t * (K + 1) = θ := by
    rw [ht]
    field_simp
  set r : ℝ := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hs : r * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hr0 hr0, by nlinarith⟩
  have differentiableOnEqExp : -Real.log (r * r) = 2 * t := by
    rw [Real.log_mul hr0.ne' hr0.ne', hr, Real.log_exp]
    ring
  have hDifferentiableOnEqBy_2 := (algebraMapInProof_157 x Y hX' (r * r) hs).2.2
  rw [differentiableOnEqExp] at hDifferentiableOnEqBy_2
  have hk := key r ⟨hr0, hr1⟩
  have hValueEqZero_18 : derivOfComplex * ballDetIdentity Y * (2 * t) ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hE) (by linarith)
  have hAevalGt_2 : K * (2 * t) ≤ θ := by nlinarith
  have habs := (abs_sub_le_iff.1 hDifferentiableOnEqBy_2).2
  linarith

end Arithmetic.Hyperbolic.Log.CircleAverageFunAddCircleAverageTheory_2
