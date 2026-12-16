import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_8.ContinuousLinearEquivHasFDerivTheory

open Arithmetic.Hyperbolic

variable {N : ℕ}

theorem arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem contDiffGt : ContDiff ℝ 2 (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem contDiffAtGtStar_2 {Y W : ℂ → Space N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) : ContDiffAt ℝ 2 (fun t => star (Y t) ⬝ᵥ W t) z := by
  simp only [dotProduct]
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ 2 (fun t => Y t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hY
  have h2 : ContDiffAt ℝ 2 (fun t => W t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hW
  have h3 : ContDiffAt ℝ 2 (fun t => starRingEnd ℂ (Y t i)) z :=
    conjCLE.contDiff.contDiffAt.comp z h1
  exact h3.mul h2

theorem contDiffAtGt_2 {Y W : ℂ → Space N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) (h0 : Y z ≠ 0) : ContDiffAt ℝ 2 (fun t => measurableEqCons (Y t) (W t)) z := by
  unfold measurableEqCons
  have hOneIdentity_12 : ContDiffAt ℝ 2 (fun t => detIdentity (Y t)) z := contDiffGt.contDiffAt.comp z hY
  have hW2Impl : ContDiffAt ℝ 2 (fun t => detIdentity (W t)) z := contDiffGt.contDiffAt.comp z hW
  have hd : ContDiffAt ℝ 2 (fun t => ‖star (Y t) ⬝ᵥ W t‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (contDiffAtGtStar_2 hY hW)
  exact ((hOneIdentity_12.mul hW2Impl).sub hd).div (hOneIdentity_12.pow 2) (pow_ne_zero 2 (arithmeticPos_2 h0).ne')

theorem contDiffAtGtLog {Y : ℂ → Space N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z) (h0 : Y z ≠ 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (detIdentity (Y t))) z :=
  (contDiffGt.contDiffAt.comp z hY).log (arithmeticPos_2 h0).ne'

theorem fderivIdentity_71 {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun t => (f t : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [show (fun t => (f t : ℂ)) = ofRealCLM ∘ f from rfl, h]
  simp

theorem fderivEqStarRingEnd_3 {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderivInProof_2 (fun t => (f t : ℂ)) z 1 = starRingEnd ℂ (endInProof_2 (fun t => (f t : ℂ)) z 1) := by
  simp only [fderivInProof_2, endInProof_2, fderivIdentity_71 hf, smul_eq_mul, mul_one, map_div₀, map_sub, map_mul,
    conj_ofReal, conj_I, map_ofNat]
  ring


theorem fderivIdentity_82 {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    fderivInProof_2 (fun t => endInProof_2 (fun s => (f s : ℂ)) t 1) z 1 = (fderivInProof f z 1 : ℂ) := by
  have logHeightLeFinrank : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have heq : (fun t => endInProof_2 (fun s => (f s : ℂ)) t 1) =ᶠ[𝓝 z]
      fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ)) := by
    filter_upwards [logHeightLeFinrank] with t ht
    simp only [endInProof_2, fderivIdentity_71 ht, smul_eq_mul, mul_one]
    ring
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hA : ∀ w : ℂ, HasFDerivAt (fun t => ((fderiv ℝ f t w : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip w)) z :=
    fun w => ofRealCLM.hasFDerivAt.comp z (hD.clm_apply (hasFDerivAt_const w z))
  have hB : HasFDerivAt (fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ))) _ z :=
    ((hA 1).sub ((hA I).const_mul I)).const_mul (2⁻¹ : ℂ)
  have hsymm := (hf.isSymmSndFDerivAt (by simp)) 1 I
  simp only [fderivInProof_2, heq.fderiv_eq, hB.fderiv, fderivInProof]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, ofRealCLM_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    zero_add, mul_one]
  rw [hsymm]
  push_cast
  linear_combination (-((fderiv ℝ (fderiv ℝ f) z I I : ℝ) : ℂ) / 4) * I_mul_I

theorem fderivEqDeriv (hL : SpaceContDiffAtCondition) (hR : DepLamAllDepData) {X : ℂ → Space N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (h0 : X z ≠ 0) : fderivInProof (fun t => Real.log (detIdentity (X t))) z 1 = measurableEqCons (X z) (deriv X z) := by
  have h2 : ContDiffAt ℝ 2 (fun y : Space N => Real.log (detIdentity y)) (X z) :=
    contDiffGt.contDiffAt.log (arithmeticPos_2 h0).ne'
  have h := hL.2.1 ℂ (Space N) (fun y => Real.log (detIdentity y)) X z 1 h2 hX
  rw [show (fun t => Real.log (detIdentity (X t))) = (fun y : Space N => Real.log (detIdentity y)) ∘ X from rfl, h]
  exact ((hR N 0).2 (X z) h0).2 (fderiv ℂ X z 1) |>.1

theorem continuousAtGt_5 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => endInProof_2 g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [endInProof_2]
  exact ((h.clm_apply continuousAt_const).sub
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem continuousAtGtFderiv_2 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => fderivInProof_2 g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [fderivInProof_2]
  exact ((h.clm_apply continuousAt_const).add
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem contDiffAtGt_3 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (fun t => endInProof_2 g t 1) z := by
  have h := hg.fderiv_right (m := 1) (by norm_num)
  simp only [endInProof_2]
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2


theorem valueNonneg_9 (y : Space N) : 0 ≤ detIdentity y := Finset.sum_nonneg fun _ _ => by positivity

theorem detIdentityLeOne {X : ℂ → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    detIdentity (X z) ≤ 1 := by
  set L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).symm
  have hn : ∀ t, ‖L (X t)‖ ^ 2 = detIdentity (X t) := fun t => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, detIdentity]
  have hd : DiffContOnCl ℂ (fun t => L (X t)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun t ht => (L.differentiableAt.comp t (hX t ht).differentiableAt).differentiableWithinAt
  have hC : ∀ t ∈ frontier (ball (0 : ℂ) 1), ‖L (X t)‖ ≤ 1 := by
    intro t ht
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 := hS t ht
    rw [← hn] at h1
    nlinarith [norm_nonneg (L (X t))]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hC
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rw [← hn]
  nlinarith [norm_nonneg (L (X z))]

theorem fderivNonneg_7 {X : ℂ → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hClosedBallMembership : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) (hS : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ fderiv ℝ (fun t => Real.log (detIdentity (X t))) z z := by
  have hAdjoinMembership_2 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hmax : IsMaxOn (fun t => Real.log (detIdentity (X t))) (closedBall 0 1) z := by
    refine isMaxOn_iff.2 fun t ht => ?_
    rw [hS z hz, Real.log_one]
    exact Real.log_nonpos (valueNonneg_9 _) (detIdentityLeOne hX hS ht)
  have hdiff : DifferentiableAt ℝ (fun t => Real.log (detIdentity (X t))) z :=
    (contDiffAtGtLog ((hX z hAdjoinMembership_2).contDiffAt.restrict_scalars ℝ) (hClosedBallMembership z hAdjoinMembership_2)).differentiableAt
      (by norm_num)
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel]
    exact (convex_closedBall 0 1).segment_subset hAdjoinMembership_2 (mem_closedBall_self zero_le_one)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at h
  linarith


theorem mulEqFderiv_3 (c : ℝ) {l : ℂ → ℝ} {z : ℂ} (hl : DifferentiableAt ℝ l z) :
    ((c : ℂ) * endInProof_2 (fun t => (l t : ℂ)) z 1 * z).re = c * fderiv ℝ l z z / 2 := by
  have hlinImpl : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  have hz : fderiv ℝ l z z = z.re * fderiv ℝ l z 1 + z.im * fderiv ℝ l z I := by
    rw [congrArg (fderiv ℝ l z) hlinImpl, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hz]
  simp only [endInProof_2, fderivIdentity_71 hl, smul_eq_mul, mul_one, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem ballBound_7 (hL : SpaceContDiffAtCondition) (hG : ClosedBallContDiffAtCondition) (hR : DepLamAllDepData)
    (X V : ℂ → Space N) (A : ℝ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hClosedBallMembership : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1 ∧ measurableEqCons (X z) (V z) ≤ A) :
    ∫ z in ball (0 : ℂ) 1, 2 * (endInProof_2 (fun t => (measurableEqCons (X t) (V t) : ℂ)) z 1 *
        fderivInProof_2 (fun t => (Real.log (detIdentity (X t)) : ℂ)) z 1).re ≤
      2 * A * (∫ z in ball (0 : ℂ) 1, measurableEqCons (X z) (deriv X z)) -
        2 * ∫ z in ball (0 : ℂ) 1, measurableEqCons (X z) (V z) * measurableEqCons (X z) (deriv X z) := by
  set F : ℂ → ℝ := fun t => measurableEqCons (X t) (V t) with hArgIdentity
  set l : ℂ → ℝ := fun t => Real.log (detIdentity (X t)) with starInProof_9
  set e : ℂ → ℝ := fun t => measurableEqCons (X t) (deriv X t) with hedef
  set G : ℂ → ℂ := fun t => endInProof_2 (fun s => (l s : ℂ)) t 1 with hGdef
  set R : ℂ → ℝ := fun t => (endInProof_2 (fun s => (F s : ℂ)) t 1 * fderivInProof_2 (fun s => (l s : ℂ)) t 1).re
    with hSubmoduleConditionEqMaxSubmodule
  have hAlgebraMapIdentity_10 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z :=
    fun z hz => (hX z hz).contDiffAt.restrict_scalars ℝ
  have hVr : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 V z :=
    fun z hz => (hV z hz).contDiffAt.restrict_scalars ℝ
  have hMap_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z :=
    fun z hz => contDiffAtGt_2 (hAlgebraMapIdentity_10 z hz) (hVr z hz) (hClosedBallMembership z hz)
  have hl2Impl : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 l z :=
    fun z hz => contDiffAtGtLog (hAlgebraMapIdentity_10 z hz) (hClosedBallMembership z hz)
  have he2Impl : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 e z :=
    fun z hz => contDiffAtGt_2 (hAlgebraMapIdentity_10 z hz) ((hX z hz).deriv.contDiffAt.restrict_scalars ℝ) (hClosedBallMembership z hz)
  have hContDiffAtIdentity_21 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (F t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (hMap_2 z hz)
  have hContDiffAtIdentity_9 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (l t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (hl2Impl z hz)
  have hG1Impl : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => contDiffAtGt_3 (hContDiffAtIdentity_9 z hz)
  have hg1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z :=
    fun z hz => (contDiffAt_const.sub ((hContDiffAtIdentity_21 z hz).of_le (by norm_num))).mul (hG1Impl z hz)
  have hptImpl : ∀ z ∈ closedBall (0 : ℂ) 1,
      (fderivInProof_2 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re = (A - F z) * e z - R z := by
    intro z hz
    have hu : HasFDerivAt (fun t => (A : ℂ) - (F t : ℂ)) (-(fderiv ℝ (fun t => (F t : ℂ)) z)) z :=
      ((hContDiffAtIdentity_21 z hz).differentiableAt (by norm_num)).hasFDerivAt.const_sub (A : ℂ)
    have hvImpl : HasFDerivAt G (fderiv ℝ G z) z := ((hG1Impl z hz).differentiableAt (by norm_num)).hasFDerivAt
    have torsionPoints : fderivInProof_2 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1 =
        ((A : ℂ) - F z) * fderivInProof_2 G z 1 - G z * fderivInProof_2 (fun t => (F t : ℂ)) z 1 := by
      have hm : HasFDerivAt (fun t => ((A : ℂ) - (F t : ℂ)) * G t) _ z := hu.mul hvImpl
      unfold fderivInProof_2
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        neg_apply]
      ring
    have hlev : fderivInProof_2 G z 1 = (e z : ℂ) := by
      rw [hGdef, fderivIdentity_82 (hl2Impl z hz), fderivEqDeriv hL hR (hX z hz) (hClosedBallMembership z hz)]
    have finiteDimensionalInProof_43 := fderivEqStarRingEnd_3 ((hMap_2 z hz).differentiableAt (by norm_num))
    have hLdNonneg : G z = starRingEnd ℂ (fderivInProof_2 (fun t => (l t : ℂ)) z 1) := by
      rw [fderivEqStarRingEnd_3 ((hl2Impl z hz).differentiableAt (by norm_num)), Complex.conj_conj]
    rw [torsionPoints, hlev, finiteDimensionalInProof_43, hLdNonneg, ← map_mul]
    simp only [hSubmoduleConditionEqMaxSubmodule, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im]
    ring
  have hI : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) → IntegrableOn f (ball 0 1) :=
    fun f hf => (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have qIdentity : ContinuousOn e (closedBall 0 1) := fun z hz => (he2Impl z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (closedBall 0 1) := fun z hz => (hMap_2 z hz).continuousAt.continuousWithinAt
  have houseCoeff : ContinuousOn R (closedBall 0 1) := fun z hz =>
    (Complex.continuous_re.continuousAt.comp ((continuousAtGt_5 ((hContDiffAtIdentity_21 z hz).of_le (by norm_num))).mul
      (continuousAtGtFderiv_2 ((hContDiffAtIdentity_9 z hz).of_le (by norm_num))))).continuousWithinAt
  have hS2 := hG.2 _ hg1
  have hci : CircleIntegrable (fun t => ((A : ℂ) - (F t : ℂ)) * G t * t) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      (((hg1 z (sphere_subset_closedBall hz)).continuousAt).mul continuousAt_id).continuousWithinAt
  have hdc : ContinuousOn (fun z => fderivInProof_2 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (closedBall 0 1) :=
    fun z hz => (continuousAtGtFderiv_2 (hg1 z hz)).continuousWithinAt
  have hdi : IntegrableOn (fun z => fderivInProof_2 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (ball 0 1) :=
    (hdc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have houseNonneg : 0 ≤ ∫ z in ball (0 : ℂ) 1, (fderivInProof_2 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re := by
    have hreImpl := integral_re hdi
    simp only [RCLike.re_to_complex] at hreImpl
    rw [hreImpl, hS2, Complex.re_ofReal_mul]
    apply mul_nonneg Real.pi_pos.le
    rw [← Complex.reCLM_apply, ← reCLM.circleAverage_comp_comm hci]
    apply Real.circleAverage_nonneg_of_nonneg
    intro t ht
    rw [abs_one] at ht
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((A : ℂ) - (F t : ℂ)) = ((A - F t : ℝ) : ℂ) by push_cast; rfl]
    rw [mulEqFderiv_3 _ ((hl2Impl t (sphere_subset_closedBall ht)).differentiableAt (by norm_num))]
    have h1 := fderivNonneg_7 hX hClosedBallMembership (fun z hz => (hS z hz).1) ht
    have h2 := sub_nonneg.2 (hS t ht).2
    exact div_nonneg (mul_nonneg h2 h1) zero_le_two
  have hcongrImpl : ∫ z in ball (0 : ℂ) 1, (fderivInProof_2 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re =
      ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) :=
    setIntegral_congr_fun measurableSet_ball fun z hz => hptImpl z (ball_subset_closedBall hz)
  have hsplit : ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) =
      A * (∫ z in ball (0 : ℂ) 1, e z) - (∫ z in ball (0 : ℂ) 1, F z * e z) -
        ∫ z in ball (0 : ℂ) 1, R z := by
    have hMatrixNonneg : ContinuousOn (fun z => (A - F z) * e z) (closedBall 0 1) :=
      (continuousOn_const.sub hFc).mul qIdentity
    rw [integral_sub (hI _ hMatrixNonneg) (hI _ houseCoeff)]
    have hfunImpl : (fun z => (A - F z) * e z) = fun z => A * e z - F z * e z := by
      funext z
      ring
    rw [hfunImpl, integral_sub (hI (fun z => A * e z) (continuousOn_const.mul qIdentity))
      (hI (fun z => F z * e z) (hFc.mul qIdentity)), integral_const_mul]
  show ∫ z in ball (0 : ℂ) 1, 2 * R z ≤ 2 * A * (∫ z in ball (0 : ℂ) 1, e z) -
    2 * ∫ z in ball (0 : ℂ) 1, F z * e z
  rw [integral_const_mul]
  linarith

end Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_8.ContinuousLinearEquivHasFDerivTheory
