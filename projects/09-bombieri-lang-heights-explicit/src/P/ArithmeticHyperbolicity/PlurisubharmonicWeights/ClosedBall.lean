import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.BallBound
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DerivStar
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.BallBound
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConjIdentity

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
namespace Arithmetic.Hyperbolic

private theorem continuousOnGtClosedBall {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => endInProof_2 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold endInProof_2
  fun_prop

private theorem continuousOnGtFderiv_6 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => fderivInProof_2 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold fderivInProof_2
  fun_prop

private theorem continuousOnGtFderiv_5 {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => fderivInProof f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.fderiv.continuousOn
  unfold fderivInProof
  fun_prop

private theorem analyticOnNhdGtClosedBall {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    AnalyticOnNhd ℝ (fun t => (f t : ℂ)) (closedBall 0 1) := fun z hz =>
  Complex.ofRealCLM.analyticAt _ |>.comp (hf z hz)

private theorem integrableOnBall_2 {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem continuousOnGtDetIdentity_3 {N : ℕ} {X : ℂ → Space N} {s : Set ℂ} (hX : ContinuousOn X s) :
    ContinuousOn (fun z => detIdentity (X z)) s := by
  unfold detIdentity
  have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
  fun_prop

private theorem arithmeticPos_2 {N : ℕ} {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  unfold detIdentity
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hi; positivity) (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private theorem continuousOnGt_4 {N : ℕ} {X V : ℂ → Space N} {s : Set ℂ} (hX : ContinuousOn X s)
    (hV : ContinuousOn V s) (hClosedBallMembership : ∀ z ∈ s, X z ≠ 0) : ContinuousOn (fun z => measurableEqCons (X z) (V z)) s := by
  have h1 := continuousOnGtDetIdentity_3 hX
  have h2 := continuousOnGtDetIdentity_3 hV
  have h3 : ContinuousOn (fun z => star (X z) ⬝ᵥ V z) s := by
    unfold dotProduct
    have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
    have : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
    simp only [Pi.star_apply]
    fun_prop
  unfold measurableEqCons
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : 0 < detIdentity (X z) := by
    unfold detIdentity
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hClosedBallMembership z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  positivity

theorem closedBallInProof_3 : ArithmeticHyperbolicCondition_8 := by
  intro hL hG hR hBallMembership N T
  obtain ⟨C, hC⟩ := ArithmeticHyperbolicCondition_8.ConjCLEApplyAnalyticAtLogTheory.closedBallLeBall_2 N T
  refine ⟨4 * C, ?_⟩
  intro X V A eqnsInProof_3 hVbImpl hNormLeT hS
  have hX := eqnsInProof_3.1
  have hV := hVbImpl.1
  have hClosedBallMembership : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := by
    intro z hz h0
    have := hNormLeT z hz
    simp [h0] at this
    linarith
  set P : ℂ → ℂ := fun t => star (X t) ⬝ᵥ V t / detIdentity (X t) with hPdef
  obtain ⟨hClosedBall_10, hAnalyticOnNhdIdentity, hAnalyticAtIdentity_9⟩ := ArithmeticHyperbolicCondition_8.ConjCLEApplyAnalyticAtLogTheory.analyticOnNhdGtStar hX hV hClosedBallMembership
  obtain ⟨a, b, ha, hb, hab⟩ := hBallMembership P (fun z hz => hClosedBall_10 z (sphere_subset_closedBall hz))
  have hPc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z := fun z hz => (hClosedBall_10 z hz).contDiffAt
  have hB := ArithmeticHyperbolicCondition_8.FderivStarStarLTheory.ballBound_3 hG P a b hPc ha hb hab
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := hC X V eqnsInProof_3 hVbImpl hNormLeT
  have ha' : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  have hClosedBall_6 := continuousOnGtClosedBall hClosedBall_10
  have hClosedBall_5 := continuousOnGtFderiv_6 hClosedBall_10
  have i1Impl : IntegrableOn (fun z => ‖endInProof_2 P z 1 - deriv a z‖ ^ 2) (ball (0 : ℂ) 1) :=
    integrableOnBall_2 (by fun_prop)
  have i3Impl : IntegrableOn (fun z => ‖fderivInProof_2 P z 1‖ ^ 2) (ball (0 : ℂ) 1) := integrableOnBall_2 (by fun_prop)
  refine ⟨a, ha, ?_, ?_⟩
  · calc ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2
        ≤ ∫ z in ball (0 : ℂ) 1, (2 * ‖endInProof_2 P z 1‖ ^ 2 + 2 * ‖endInProof_2 P z 1 - deriv a z‖ ^ 2) := by
          refine setIntegral_mono_on (integrableOnBall_2 (by fun_prop)) (integrableOnBall_2 (by fun_prop)) measurableSet_ball
            fun z _ => ?_
          have h := norm_sub_le (endInProof_2 P z 1) (endInProof_2 P z 1 - deriv a z)
          simp only [sub_sub_cancel] at h
          nlinarith [norm_nonneg (deriv a z), norm_nonneg (endInProof_2 P z 1),
            norm_nonneg (endInProof_2 P z 1 - deriv a z), sq_nonneg (‖endInProof_2 P z 1‖ - ‖endInProof_2 P z 1 - deriv a z‖)]
      _ = (2 * ∫ z in ball (0 : ℂ) 1, ‖endInProof_2 P z 1‖ ^ 2) +
            2 * ∫ z in ball (0 : ℂ) 1, ‖endInProof_2 P z 1 - deriv a z‖ ^ 2 := by
          rw [integral_add ((integrableOnBall_2 (by fun_prop)).const_mul 2) (i1Impl.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * C := by
          have e1 : ∫ z in ball (0 : ℂ) 1, ‖endInProof_2 P z 1‖ ^ 2 ≤ C := hcomapImpl
          have e2 : ∫ z in ball (0 : ℂ) 1, ‖fderivInProof_2 P z 1‖ ^ 2 ≤ C := submoduleMatrix_8
          linarith
  · set F : ℂ → ℝ := fun t => measurableEqCons (X t) (V t) with hArgIdentity
    set e : ℂ → ℝ := fun z => measurableEqCons (X z) (deriv X z) with hedef
    have hXc : ContinuousOn X (closedBall 0 1) := hX.continuousOn
    have indepInProof_47 : ContinuousOn (deriv X) (closedBall 0 1) := hX.deriv.continuousOn
    have ce : ContinuousOn e (closedBall 0 1) := continuousOnGt_4 hXc indepInProof_47 hClosedBallMembership
    have cF : ContinuousOn F (closedBall 0 1) := continuousOnGt_4 hXc hV.continuousOn hClosedBallMembership
    have i2Impl : IntegrableOn (fun z => fderivInProof F z 1) (ball (0 : ℂ) 1) := integrableOnBall_2 (continuousOnGtFderiv_5 hAnalyticOnNhdIdentity)
    have ofNatCond := continuousOnGtClosedBall (analyticOnNhdGtClosedBall hAnalyticOnNhdIdentity)
    have ofNatCond_2 := continuousOnGtFderiv_6 (analyticOnNhdGtClosedBall hAnalyticAtIdentity_9)
    have i4Impl : IntegrableOn (fun z => 2 * (endInProof_2 (fun t => (F t : ℂ)) z 1 *
        fderivInProof_2 (fun t => (Real.log (detIdentity (X t)) : ℂ)) z 1).re) (ball (0 : ℂ) 1) :=
      integrableOnBall_2 (by fun_prop)
    have key : ballDetIdentity_2 X V a = ∫ z in ball (0 : ℂ) 1, (‖endInProof_2 P z 1 - deriv a z‖ ^ 2 + fderivInProof F z 1 +
        ‖fderivInProof_2 P z 1‖ ^ 2 + 2 * (endInProof_2 (fun t => (F t : ℂ)) z 1 *
          fderivInProof_2 (fun t => (Real.log (detIdentity (X t)) : ℂ)) z 1).re) := by
      unfold ballDetIdentity_2
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact ArithmeticHyperbolicCondition_8.OfRealMemSlitPlaneHasDerivAtLogTheory.derivEqStar X V a z (hX z hz') (hV z hz') (hClosedBallMembership z hz')
    have s1 := integral_add ((i1Impl.add i2Impl).add i3Impl) i4Impl
    have s2 := integral_add (i1Impl.add i2Impl) i3Impl
    have s3Impl := integral_add i1Impl i2Impl
    simp only [Pi.add_apply] at s1 s2
    rw [key, s1, s2, s3Impl]
    have h3 : ∫ z in ball (0 : ℂ) 1, ‖fderivInProof_2 P z 1‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, F z * e z := by
      refine setIntegral_mono_on i3Impl (integrableOnBall_2 (cF.mul ce)) measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact (ArithmeticHyperbolicCondition_8.OfRealMemSlitPlaneHasDerivAtLogTheory.starLeDeriv X V z (hX z hz') (hV z hz') (hClosedBallMembership z hz')).trans_eq (mul_comm _ _)
    have h4 : ∫ z in ball (0 : ℂ) 1, 2 * (endInProof_2 (fun t => (F t : ℂ)) z 1 *
        fderivInProof_2 (fun t => (Real.log (detIdentity (X t)) : ℂ)) z 1).re ≤
        2 * A * (∫ z in ball (0 : ℂ) 1, e z) - 2 * ∫ z in ball (0 : ℂ) 1, F z * e z :=
      ArithmeticHyperbolicCondition_8.ContinuousLinearEquivHasFDerivTheory.ballBound_7 hL hG hR X V A hX hV hClosedBallMembership hS
    have hNumEqBy : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hA : 0 ≤ A := le_trans (((hR N 0).2 (X 1) (hClosedBallMembership 1 (sphere_subset_closedBall hNumEqBy))).2 (V 1)).2.1
      (hS 1 hNumEqBy).2
    have hE : ∫ z in ball (0 : ℂ) 1, e z ≤ ballDetIdentity X := by
      refine setIntegral_mono_on (integrableOnBall_2 ce) (integrableOnBall_2 (ContinuousOn.div (continuousOnGtDetIdentity_3 indepInProof_47) (continuousOnGtDetIdentity_3 hXc)
        fun z hz => (arithmeticPos_2 (hClosedBallMembership z hz)).ne')) measurableSet_ball fun z hz => ?_
      exact (((hR N 0).2 (X z) (hClosedBallMembership z (ball_subset_closedBall hz))).2 (deriv X z)).2.2.1
    have hMulLeExp_5 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * A)
    linarith

end Arithmetic.Hyperbolic
