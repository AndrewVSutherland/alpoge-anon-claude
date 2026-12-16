import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.EmbZeta

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.GL.CexpTendstoLogAtTopTheory

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem singleIdentity_9 (a b : ℂ) : eeImpl (a + b) = eeImpl a * eeImpl b := by
  unfold eeImpl
  rw [mul_add, Complex.exp_add]

theorem oneIdentity_19 : eeImpl 0 = 1 := by
  simp [eeImpl]

theorem normEqExp (w : ℂ) : ‖eeImpl w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  unfold eeImpl
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem analyticAtInProof_55 {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (finsuppStrictBound : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => L w.2.2) finsuppStrictBound := by
  have h := ((LinearMap.toContinuousLinearMap L).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt finsuppStrictBound
  exact h

theorem analyticAtInProof_38 {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (finsuppStrictBound : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => eeImpl (L w.2.2)) finsuppStrictBound := by
  show AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) finsuppStrictBound
  exact (analyticAt_const.mul (analyticAtInProof_55 L finsuppStrictBound)).cexp'

theorem analyticAtInProof_29 {r p N : ℕ} (i : Fin r)
    (finsuppStrictBound : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.1 i) finsuppStrictBound := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ)))).analyticAt finsuppStrictBound
  exact h

theorem analyticAtInProof_19 {r p N : ℕ} (i : Fin p)
    (finsuppStrictBound : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.1 i) finsuppStrictBound := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt finsuppStrictBound
  exact h

theorem sumBound_76 (y a l b K C : ℝ) (hK : 0 ≤ K) (hl : l ≤ K)
    (hy : 1 + |C| + 2 * Real.pi * K ≤ y) (h : y ^ 2 < a + l + b) :
    -(2 * Real.pi * (a + b)) ≤ y * -C := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have hy1 : 1 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have h1 : y * (1 + |C| + 2 * Real.pi * K) ≤ y * y := mul_le_mul_of_nonneg_left hy hy0
  have h2 : 2 * Real.pi * K ≤ y * (2 * Real.pi * K) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) hK) hy1
  have h3 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hy0
  have h4 : y * y ≤ 2 * Real.pi * (y * y) := le_mul_of_one_le_left (mul_self_nonneg y) (by linarith)
  have h5 : 2 * Real.pi * (y * y - K) ≤ 2 * Real.pi * (a + b) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

def lamExpNeZero {ℓ : ℕ} (naturalInProof_46 : ℕ → ℂ) (κ' : Fin ℓ → ℚ) : IdealIndRenameBindData ℓ where
  r := 0
  p := 1
  lam := fun _ _ => 0
  c := fun m _ => eeImpl (naturalInProof_46 m)
  κ := fun _ => κ'
  algebraMapDistinct_2 := fun _ _ => Complex.exp_ne_zero _
  tendstoGtLam_3 := tendsto_const_nhds

def lamOneNeZero {ℓ : ℕ} (q0 : ℕ → ℂ) (qs : ℂ) (h : Tendsto q0 filterInProof_5 (𝓝 qs)) : IdealIndRenameBindData ℓ where
  r := 1
  p := 0
  lam := fun m _ => q0 m - qs
  c := fun _ _ => 1
  κ := fun _ _ => 0
  algebraMapDistinct_2 := fun _ _ => one_ne_zero
  tendstoGtLam_3 := tendsto_pi_nhds.mpr fun _ => by simpa using h.sub_const qs

theorem sumGt_74 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : submoduleInProof_26 T) (S : SequenceOfBlowups_2 N ℓ) (hB : Base T S)
    (naturalInProof_46 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hI : subringInProof_3 S (fun m x => submoduleInProof_23 T m < (naturalInProof_46 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) :
    ArgCondition_3 T S (fun m x => φ (eeImpl (naturalInProof_46 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i))) := by
  refine ⟨lamExpNeZero naturalInProof_46 κ', (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
    φ (w.2.1 0 * eeImpl (L w.2.2))), ?_, ?_⟩
  · intro C
    obtain ⟨η, hη, hToContinuousLinearMap⟩ := hB
    have differentiableOnEqExp : Tendsto (fun m => Real.log (T m)) filterInProof_5 atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [hToContinuousLinearMap, hI,
      differentiableOnEqExp.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m hMatrixBound_2 hIm hLLeM
    intro x hx
    have coefficientNormInProof : 1 ≤ T m := hT.2 m
    have hLtOfLtOfLeIdentity : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hLtOfLtOfLeIdentity.le _)]
    intro j
    simp only [IdealIndRenameBindData.isUnitIffEval, lamExpNeZero]
    rw [← singleIdentity_9, normEqExp, Real.rpow_def_of_pos hLtOfLtOfLeIdentity, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (hMatrixBound_2 x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by linarith))
    have hBlockTriangularEqBy : (L x.1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1).im ≤ |(L x.1).im| := le_abs_self _
        _ ≤ ‖L x.1‖ := Complex.abs_im_le_norm _
        _ = ‖(LinearMap.toContinuousLinearMap L) x.1‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have hIdealDistinct := hIm x hx
    rw [Complex.add_im, Complex.add_im] at hIdealDistinct
    unfold submoduleInProof_23 at hIdealDistinct
    exact sumBound_76 _ _ _ _ _ _ (norm_nonneg _) hBlockTriangularEqBy hLLeM hIdealDistinct
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
          w.2.1 0 * eeImpl (L w.2.2)) 0 = 0 := by simp
      exact AnalyticAt.comp_of_eq (hφ 0 (Metric.mem_ball_self one_pos))
        ((analyticAtInProof_19 0 0).mul (analyticAtInProof_38 L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [IdealIndRenameBindData.arg, IdealIndRenameBindData.isUnitIffEval, lamExpNeZero, one_mul]
      rw [singleIdentity_9, singleIdentity_9]
      ring_nf

theorem metricClosedBallGt {N ℓ : ℕ} (T : ℕ → ℝ) (hT : submoduleInProof_26 T) (S : SequenceOfBlowups_2 N ℓ)
    (naturalInProof_46 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hq : ∀ᶠ m in filterInProof_5, ‖eeImpl (naturalInProof_46 m)‖ ≤ 1 / 2) :
    ArgCondition_3 T S (fun m x => φ (eeImpl (naturalInProof_46 m + L x.1 +
      ∑ i, (((0 : Fin ℓ → ℚ) i : ℚ) : ℂ) * x.2 i))) := by
  have logHeightLeFinrank : ∀ᶠ m in filterInProof_5, eeImpl (naturalInProof_46 m) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hq] with m hm
    simpa using hm
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => eeImpl (naturalInProof_46 m)) (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr logHeightLeFinrank))
  have ht : Tendsto (fun m => eeImpl (naturalInProof_46 m)) filterInProof_5 (𝓝 qs) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have hMetricEqBy : qs ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall] at hqs
    rw [Metric.mem_ball]
    linarith
  refine ⟨lamOneNeZero (fun m => eeImpl (naturalInProof_46 m)) qs ht, (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
    φ ((qs + w.1 0) * eeImpl (L w.2.2))), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have hLtOfLtOfLeIdentity : 0 < T m := by linarith [hT.2 m]
    show ‖(lamOneNeZero (fun m => eeImpl (naturalInProof_46 m)) qs ht).isUnitIffEval m x.2‖ ≤ T m ^ (-C)
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hLtOfLtOfLeIdentity.le _)]
    intro j
    exact j.elim0
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
          (qs + w.1 0) * eeImpl (L w.2.2)) 0 = qs := by simp [oneIdentity_19]
      exact AnalyticAt.comp_of_eq (hφ qs hMetricEqBy)
        ((analyticAt_const.add (analyticAtInProof_29 0 0)).mul (analyticAtInProof_38 L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [IdealIndRenameBindData.arg, lamOneNeZero, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, add_sub_cancel]
      rw [singleIdentity_9]

end

end UnlikelyIntersections.GL.CexpTendstoLogAtTopTheory

namespace UnlikelyIntersections.GL

open UnlikelyIntersections.F

theorem sumGt_24 : UnlikelyIntersections.GL.SubmoduleSequenceOfBlowupsCondition := by
  intro N ℓ T hT S hB naturalInProof_46 L κ' φ hφ h
  rcases h with ⟨hκ, hq⟩ | hI
  · subst hκ
    exact CexpTendstoLogAtTopTheory.metricClosedBallGt T hT S naturalInProof_46 L φ hφ hq
  · exact CexpTendstoLogAtTopTheory.sumGt_74 T hT S hB naturalInProof_46 L κ' φ hφ hI

end UnlikelyIntersections.GL
