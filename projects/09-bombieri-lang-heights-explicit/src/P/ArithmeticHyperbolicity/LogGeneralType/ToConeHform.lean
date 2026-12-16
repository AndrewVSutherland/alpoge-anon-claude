import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.CircleAverageLeM
import P.ArithmeticHyperbolicity.LogGeneralType.SpaceIdentity
import P.ArithmeticHyperbolicity.LogGeneralType.SphereLeAdd
import P.ArithmeticHyperbolicity.LogGeneralType.CircleIntegrableEqCircleAverage
import P.ArithmeticHyperbolicity.LogGeneralType.CircleIntegrableGtCircleAverage

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open Arithmetic.Hyperbolic.StepProofs.EtaleCoordinatesCondition_3

namespace Arithmetic.Hyperbolic


theorem toConeHform : EtaleCoordinatesCondition_3 := by
  intro hG logMax_19 extInProof_5 hSubmoduleLeM pderivInProof_11 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, hSizeLePow, hSpaceIdentityToCone, hfr⟩ := NormAddAnalyticAtSumTheory.spaceIdentity_4 extInProof_5 pderivInProof_11 C.toCone ρ T hρ
  obtain ⟨s₀, hs₀, hform⟩ := UniformContinuousOnIffUniformTheory.sphereLeAdd hSubmoduleLeM C δ φ ρ T hφ hρ η hη
  have hCircleAverage_5 := (hSubmoduleLeM N n C δ φ hφ).2.2.2
  have hCircleAverage_4 := (hSubmoduleLeM N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min hSizeLePow hs₀)] with s hs
  intro X B L V Y hX hV hY
  obtain ⟨F, hF⟩ := hfr X B L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have hTransLeIdentity_4 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have hLtOfLtOfLeIdentity_14 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  obtain ⟨W, R, -, hIndepIdentity⟩ := hY.2
  have hAnalyticAtEqAnalyticAtId : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (ball_subset_ball hSpaceIdentityToCone ht) z hz).1
  have hY0Impl : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (hIndepIdentity t (ball_subset_ball hSpaceIdentityToCone ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self hSizeLePow
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (hIndepIdentity 0 (ball_subset_ball hSpaceIdentityToCone h0)).2.1 z hz
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => logDetIdentity δ φ (Y t z) (F t z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.ballLog δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - logDetIdentity δ φ (X 0) (F 0 0) := by
    intro t ht
    subst hP
    rw [hCircleAverage_5 (Y t) (F t) (fun z hz => (hAnalyticAtEqAnalyticAtId t ht z hz).comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).2), hY0Impl t ht, (hF t ht).2]
  have hBallIdentity_3 : C.ballLog δ φ X = Real.circleAverage (P 0) 0 1 - logDetIdentity δ φ (X 0) (F 0 0) := by
    subst hP
    rw [hCircleAverage_5 X (F 0) hX.2.1.1 (fun z hz => ((hF 0 h0).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => by rw [← hYX z hz]; exact ((hF 0 h0).1 z hz).2)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have hSsubImpl : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball hTransLeIdentity_4 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact UniformContinuousOnIffUniformTheory.continuousOnGt logMax_19 C.toCone δ φ hφ _ Y F
      (fun p hp => (hAnalyticAtEqAnalyticAtId p.1 (hSsubImpl p hp).1 p.2 (hSsubImpl p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (hSsubImpl p hp).1).1 p.2 (hSsubImpl p hp).2).1.continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (hSsubImpl p hp).1).1 p.2 (hSsubImpl p hp).2).2)
  have habs : |s| = s := abs_of_pos hs0
  have hContinuousOnIdentity : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := IntervalIntegralIntervalIntegralTheory.circleIntegrableEqCircleAverage P s hContinuousOnIdentity
  have hIntIdentity := CircleIntegrableDefCircleMapMemTheory.circleIntegrableGtCircleAverage P s hContinuousOnIdentity
  have hContinuousOnIdentity_6 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have hCircleAverage_6 := UniformContinuousOnIffUniformTheory.continuousOnGtSphere hSubmoduleLeM C δ φ T hφ X B L V hX hV
  have hK : EqOn (fun t => C.ballLog δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - logDetIdentity δ φ (X 0) (F 0 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball hTransLeIdentity_4 ht)
  have hIsIntegralEqIntermediateField : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - logDetIdentity δ φ (X 0) (F 0 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 hIsIntegralEqIntermediateField, ?_⟩
  have hptImpl : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.natDegreeIdentity δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have hzcImpl : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have hlinImpl : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have hYLePow : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) (hAnalyticAtEqAnalyticAtId _ (hmem u hu) z hzcImpl) (hlinImpl u)
    have hFu : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => F ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) ((hF _ (hmem u hu)).1 z hzcImpl).1 (hlinImpl u)
    have hClosedBall_7 : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u,
        C.OrthonormalCondition (Y ((s : ℂ) * v) z) (F ((s : ℂ) * v) z) := fun u hu =>
      Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v hvImpl => ((hF _ hvImpl).1 z hzcImpl).2
    have hJImpl := SetIntegralNonposFderivNormSqTheory.circleAverageLeM hG (fun u => logDetIdentity δ φ (Y ((s : ℂ) * u) z) (F ((s : ℂ) * u) z)) (s ^ 2 * (C.natDegreeIdentity δ φ (X z) (V z) + η))
      (fun u hu => (hCircleAverage_4 _ _ u (hYLePow u hu) (hFu u hu) (hClosedBall_7 u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(hCircleAverage_4 _ _ u (hYLePow u hu') (hFu u hu') (hClosedBall_7 u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, UniformContinuousOnIffUniformTheory.powIdentity_127]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply hform X B L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at hJImpl ⊢
    linarith
  have hCircleIntegrableIdentity : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.natDegreeIdentity δ φ (X z) (V z) + η)) 0 1 :=
    (hContinuousOnIdentity_6.add (continuousOn_const.mul (hCircleAverage_6.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono hIntIdentity hCircleIntegrableIdentity hptImpl
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.natDegreeIdentity δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := hContinuousOnIdentity_6.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.natDegreeIdentity δ φ (X z) (V z)) 0 1 := hCircleAverage_6.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.natDegreeIdentity δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (hCircleAverage_6.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.natDegreeIdentity δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.natDegreeIdentity δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, hBallIdentity_3]
  linarith

end Arithmetic.Hyperbolic
