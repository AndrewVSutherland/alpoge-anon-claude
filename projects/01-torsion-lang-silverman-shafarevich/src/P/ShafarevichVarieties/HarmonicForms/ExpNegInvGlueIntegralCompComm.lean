import Mathlib

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory Set
open scoped ContDiff

namespace ProjectiveVarieties.Hodge.FullCondition

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : (Fin n → ℂ) → ℝ}

theorem contDiffEqFderiv (n : ℕ) : ∃ κ : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ κ ∧ (∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) ∧
    (∀ z, 0 ≤ κ z) ∧ (∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z) ∧ ∫ z, κ z = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : (Fin n → ℂ) → ℝ, ∀ z, k z = expNegInvGlue (1 - ∑ j, ‖z j‖ ^ 2) := ⟨_, fun _ => rfl⟩
  have h1 : ContDiff ℝ ∞ k := by
    rw [funext hk]
    refine expNegInvGlue.contDiff.comp (contDiff_const.sub (ContDiff.sum fun j _ => ?_))
    exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ j)
  have h2 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, k y = 0 := by
    intro y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hy
    obtain ⟨j, hj⟩ := not_forall.1 hy
    have hj' : 1 < ‖y j‖ := not_le.1 hj
    have h3 : ‖y j‖ ^ 2 ≤ ∑ j, ‖y j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hk]
    exact expNegInvGlue.zero_of_nonpos (by nlinarith)
  have h3 : ∀ z, 0 ≤ k z := fun z => by rw [hk]; exact expNegInvGlue.nonneg _
  have h4 : 0 < ∫ z, k z := by
    refine h1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (HasCompactSupport.intro (isCompact_closedBall 0 1) h2) h3 ?_
    rw [hk]
    exact (expNegInvGlue.pos_of_pos (by simp)).ne'
  refine ⟨fun z => (∫ z, k z)⁻¹ * k z, contDiff_const.mul h1, fun y hy => by simp only [h2 y hy, mul_zero],
    fun z => mul_nonneg (inv_nonneg.2 h4.le) (h3 z), fun u z hu => ?_, ?_⟩
  · have : k (u • z) = k z := by simp only [hk, Pi.smul_apply, norm_smul, hu, one_mul]
    simp only [this]
  · rw [integral_const_mul, inv_mul_cancel₀ h4.ne']

theorem univGtEval (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {g : (Fin n → ℂ) → F}
    (hg : Continuous g) : Integrable fun z => κ z • g z :=
  (toSubringInProof.smul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => by simp only [Pi.smul_apply', mvPolynomialInProof y hy, zero_smul])

def isUnitIffEval (n : ℕ) (ε : ℝ) : Measure ((Fin n → ℂ) × ℝ) := volume.prod (volume.restrict (Ioc 0 ε))

instance (ε : ℝ) : SFinite (isUnitIffEval n ε) := by unfold isUnitIffEval; infer_instance

theorem prodEqVolume (ε : ℝ) : isUnitIffEval n ε = (volume.prod volume).restrict (univ ×ˢ Ioc 0 ε) := by
  rw [isUnitIffEval, ← Measure.prod_restrict, Measure.restrict_univ]

theorem integrableGt_11 (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (ε : ℝ)
    {g : (Fin n → ℂ) × ℝ → F} (hg : Continuous g) : Integrable (fun p => κ p.1 • g p) (isUnitIffEval n ε) := by
  rw [prodEqVolume]
  have hc : Continuous fun p : (Fin n → ℂ) × ℝ => κ p.1 • g p := (toSubringInProof.comp continuous_fst).smul hg
  have h1 : IntegrableOn (fun p : (Fin n → ℂ) × ℝ => κ p.1 • g p) (closedBall 0 1 ×ˢ Icc 0 ε) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact ((isCompact_closedBall 0 1).prod isCompact_Icc)
  refine h1.of_forall_diff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp => ?_
  have : p.1 ∉ closedBall (0 : Fin n → ℂ) 1 := fun h => hp.2 ⟨h, Ioc_subset_Icc_self hp.1.2⟩
  simp only [mvPolynomialInProof _ this, zero_smul]

theorem integralIdentity_57 (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {g : (Fin n → ℂ) × ℝ → F} (hg : Continuous g) :
    ∫ p, κ p.1 • g p ∂isUnitIffEval n ε = ∫ z, ∫ s in (0 : ℝ)..ε, κ z • g (z, s) := by
  have h := integrableGt_11 toSubringInProof mvPolynomialInProof ε hg
  rw [isUnitIffEval] at h
  rw [isUnitIffEval, integral_prod _ h]
  simp only [intervalIntegral.integral_of_le hε]

theorem normBoundInProof_36 (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {s ε : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ ε) {z : Fin n → ℂ}
    {v : F} (h : κ z • v ≠ 0) : ‖s • z‖ ≤ ε := by
  have hz : ‖z‖ ≤ 1 := by
    by_contra hz
    exact h (by rw [mvPolynomialInProof z (by rwa [mem_closedBall_zero_iff]), zero_smul])
  rw [norm_smul, Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg z]

theorem normBoundInProof_5 (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (ε : ℝ) (g : (Fin n → ℂ) × ℝ → F) :
    ∀ᵐ p ∂isUnitIffEval n ε, κ p.1 • g p ≠ 0 → ‖p.2 • p.1‖ ≤ ε := by
  rw [prodEqVolume]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with p hp h
  exact normBoundInProof_36 mvPolynomialInProof hp.2.1.le hp.2.2 h

theorem supportIdentity_10 (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (ι : (Fin n → ℂ) →L[ℝ] F →L[ℝ] F) {f : (Fin n → ℂ) → F} (hf : Continuous f) (y : Fin n → ℂ) :
    -∫ z, ∫ s in (0 : ℝ)..ε, κ z • ι z (f (y - s • z)) = ∫ p, (κ p.1 • -ι p.1) (f (y - p.2 • p.1)) ∂isUnitIffEval n ε := by
  rw [← integralIdentity_57 toSubringInProof mvPolynomialInProof hε (g := fun p => ι p.1 (f (y - p.2 • p.1))) (by fun_prop), ← integral_neg]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_neg]

theorem integrableGtSub_3 (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (ε : ℝ)
    (ι : (Fin n → ℂ) →L[ℝ] F →L[ℝ] F) {f : (Fin n → ℂ) → F} (hf : Continuous f) (y : Fin n → ℂ) :
    Integrable (fun p => (κ p.1 • -ι p.1) (f (y - p.2 • p.1))) (isUnitIffEval n ε) :=
  integrableGt_11 toSubringInProof mvPolynomialInProof ε (g := fun p => (-ι p.1) (f (y - p.2 • p.1))) (by fun_prop)

theorem integralBound_18 (k1Impl : ∀ z, 0 ≤ κ z) (g : (Fin n → ℂ) → F) : ‖∫ z, κ z • g z‖ ≤ ∫ z, κ z * ‖g z‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_smul, Real.norm_of_nonneg (k1Impl _)]

theorem homogeneousSubmoduleLeSubmodule (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (k1Impl : ∀ z, 0 ≤ κ z) (ε : ℝ)
    (ι : (Fin n → ℂ) →L[ℝ] F →L[ℝ] F) {f : (Fin n → ℂ) → F} (hf : Continuous f) (y : Fin n → ℂ) :
    ‖∫ p, (κ p.1 • -ι p.1) (f (y - p.2 • p.1)) ∂isUnitIffEval n ε‖ ≤ ∫ p, (κ p.1 • ‖ι‖) * ‖f (y - p.2 • p.1)‖ ∂isUnitIffEval n ε := by
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun p => ?_)
  · have h := integrableGt_11 toSubringInProof mvPolynomialInProof ε (g := fun p => ‖ι‖ * ‖f (y - p.2 • p.1)‖) (by fun_prop)
    simpa only [smul_eq_mul, mul_assoc] using h
  · by_cases hz : p.1 ∈ closedBall (0 : Fin n → ℂ) 1
    · rw [mem_closedBall_zero_iff] at hz
      rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (k1Impl _), ContinuousLinearMap.neg_apply, norm_neg,
        smul_eq_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((ι.le_opNorm₂ _ _).trans ?_) (k1Impl _)
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right (norm_nonneg ι) hz
    · simp [mvPolynomialInProof _ hz]

theorem integralEqMul_4 (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (k2Impl : ∫ z, κ z = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (C : ℝ) : ∫ p, κ p.1 • C ∂isUnitIffEval n ε = C * ε := by
  rw [integralIdentity_57 toSubringInProof mvPolynomialInProof hε (g := fun _ => C) continuous_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [integral_const_mul, integral_mul_const, k2Impl]
  ring

theorem integralIdentity_22 [CompleteSpace F] {Z : Type} [MeasurableSpace Z] {ν : Measure Z} (Φ : ((Fin n → ℂ) →L[ℝ] F) →L[ℝ] F)
    {D : (Fin n → ℂ) →L[ℝ] F} {g : Z → (Fin n → ℂ) →L[ℝ] F} (hg : Integrable g ν) (h : ∀ X, D X = ∫ z, g z X ∂ν) :
    Φ D = ∫ z, Φ (g z) ∂ν := by
  rw [Φ.integral_comp_comm hg]
  congr 1
  refine ContinuousLinearMap.ext fun X => ?_
  rw [h, ContinuousLinearMap.integral_apply hg]

theorem fderivEqSub [CompleteSpace F] {f : (Fin n → ℂ) → F} (hf : ContDiff ℝ ∞ f) (y z : Fin n → ℂ) (ε : ℝ) :
    ∫ s in (0 : ℝ)..ε, -fderiv ℝ f (y - s • z) z = f (y - ε • z) - f y := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have h : ∀ s ∈ uIcc (0 : ℝ) ε, HasDerivAt (fun s : ℝ => f (y - s • z)) (-fderiv ℝ f (y - s • z) z) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => y - s • z) (-z) s := by
      simpa using ((hasDerivAt_id s).smul_const z).const_sub y
    have h2 := (hf.differentiable (by simp) (y - s • z)).hasFDerivAt.comp_hasDerivAt s h1
    rw [map_neg] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem commuteInProof_6 [CompleteSpace F] (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (ε : ℝ)
    (Φ : ((Fin n → ℂ) →L[ℝ] F) →L[ℝ] F) {f : (Fin n → ℂ) → F} (hf : ContDiff ℝ ∞ f) (y : Fin n → ℂ)
    {D : (Fin n → ℂ) →L[ℝ] F} (hD : ∀ X, D X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X) :
    Φ D = ∫ z, κ z • Φ (fderiv ℝ f (y - ε • z)) := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  rw [integralIdentity_22 Φ (univGtEval toSubringInProof mvPolynomialInProof (g := fun z => fderiv ℝ f (y - ε • z)) (by fun_prop)) hD]
  simp only [map_smul]

theorem integralEqFderiv [CompleteSpace F] (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0)
    (k2Impl : ∫ z, κ z = 1) {ε : ℝ} (hε : 0 ≤ ε) (ι : (Fin n → ℂ) →L[ℝ] F →L[ℝ] F) (Φ : ((Fin n → ℂ) →L[ℝ] F) →L[ℝ] F)
    {f : (Fin n → ℂ) → F} (hf : ContDiff ℝ ∞ f)
    (aevalIff_3 : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X) (y : Fin n → ℂ)
    {D : (Fin n → ℂ) →L[ℝ] F} (hD : ∀ X, D X = ∫ p, (κ p.1 • -ι p.1) (fderiv ℝ f (y - p.2 • p.1) X) ∂isUnitIffEval n ε) :
    (∫ z, κ z • f (y - ε • z)) - f y =
      Φ D + ∫ p, (κ p.1 • -ι p.1) (Φ (fderiv ℝ f (y - p.2 • p.1))) ∂isUnitIffEval n ε := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have rEqZero := hf.continuous
  have hg : Continuous fun p : (Fin n → ℂ) × ℝ => -(ι p.1 ∘L fderiv ℝ f (y - p.2 • p.1)) :=
    (Continuous.clm_comp (by fun_prop) (by fun_prop)).neg
  have i1Impl := integrableGt_11 toSubringInProof mvPolynomialInProof ε hg
  have i2Impl := integrableGtSub_3 toSubringInProof mvPolynomialInProof ε ι (f := fun w => Φ (fderiv ℝ f w)) (by fun_prop) y
  rw [integralIdentity_22 Φ i1Impl hD, ← integral_add (Φ.integrable_comp i1Impl) i2Impl]
  have e1 : ∀ p : (Fin n → ℂ) × ℝ, Φ (κ p.1 • -(ι p.1 ∘L fderiv ℝ f (y - p.2 • p.1))) +
      (κ p.1 • -ι p.1) (Φ (fderiv ℝ f (y - p.2 • p.1))) = κ p.1 • -fderiv ℝ f (y - p.2 • p.1) p.1 := by
    intro p
    rw [← aevalIff_3, map_smul, map_neg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, ← smul_add, neg_add,
      add_comm]
  simp only [e1]
  rw [integralIdentity_57 toSubringInProof mvPolynomialInProof hε (g := fun p => -fderiv ℝ f (y - p.2 • p.1) p.1) (by fun_prop)]
  simp only [intervalIntegral.integral_smul, fderivEqSub hf, smul_sub]
  rw [integral_sub (univGtEval toSubringInProof mvPolynomialInProof (by fun_prop)) (univGtEval toSubringInProof mvPolynomialInProof continuous_const), integral_smul_const, k2Impl, one_smul]

theorem swap (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) {g : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hg : Continuous g.uncurry) (g0Impl : ∀ y ∉ K, ∀ z, g y z = 0) :
    ∫ y, ∫ z, κ z • g y z = ∫ z, ∫ y, κ z • g y z := by
  refine integral_integral_swap_of_hasCompactSupport (f := fun y z => κ z • g y z)
    ((toSubringInProof.comp continuous_snd).smul hg) (HasCompactSupport.intro (hK.prod (isCompact_closedBall 0 1)) fun p hp => ?_)
  change κ p.2 • g p.1 p.2 = 0
  by_cases h : p.1 ∈ K
  · rw [mvPolynomialInProof p.2 fun h' => hp ⟨h, h'⟩, zero_smul]
  · rw [g0Impl _ h, smul_zero]

theorem integralIdentity_27 [CompleteSpace F] (toSubringInProof : Continuous κ) (mvPolynomialInProof : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0)
    (ev : ∀ z, κ (-z) = κ z) (ε : ℝ) (B : F →L[ℝ] F →L[ℝ] ℂ) {K K' : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hK' : IsCompact K') {f f' : (Fin n → ℂ) → F} (hf : Continuous f) (hf' : Continuous f') (pairIdentity : ∀ y ∉ K, f y = 0)
    (hValueEqZero_32 : ∀ y ∉ K', f' y = 0) :
    ∫ y, B (∫ z, κ z • f (y - ε • z)) (f' y) = ∫ y, B (f y) (∫ z, κ z • f' (y - ε • z)) := by
  have e1 : ∀ y, B (∫ z, κ z • f (y - ε • z)) (f' y) = ∫ z, κ z • B (f (y - ε • z)) (f' y) := by
    intro y
    have h := (B.flip (f' y)).integral_comp_comm (univGtEval toSubringInProof mvPolynomialInProof (g := fun z => f (y - ε • z)) (by fun_prop))
    simp only [map_smul, ContinuousLinearMap.flip_apply] at h
    exact h.symm
  have e2 : ∀ y, B (f y) (∫ z, κ z • f' (y - ε • z)) = ∫ z, κ z • B (f y) (f' (y - ε • z)) := by
    intro y
    have h := (B (f y)).integral_comp_comm (univGtEval toSubringInProof mvPolynomialInProof (g := fun z => f' (y - ε • z)) (by fun_prop))
    simp only [map_smul] at h
    exact h.symm
  have c1 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => B (f (p.1 - ε • p.2)) (f' p.1) := by fun_prop
  have c2 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => B (f p.1) (f' (p.1 - ε • p.2)) := by fun_prop
  simp only [e1, e2]
  rw [swap toSubringInProof mvPolynomialInProof hK' (g := fun y z => B (f (y - ε • z)) (f' y)) c1 (fun y hy z => by simp [hValueEqZero_32 y hy]),
    swap toSubringInProof mvPolynomialInProof hK (g := fun y z => B (f y) (f' (y - ε • z))) c2 (fun y hy z => by simp [pairIdentity y hy]),
    ← integral_neg_eq_self (fun z => ∫ y, κ z • B (f y) (f' (y - ε • z)))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ev]
  rw [← integral_sub_right_eq_self (fun y => κ z • B (f y) (f' (y - ε • -z))) (ε • z)]
  simp only [smul_neg, sub_neg_eq_add, sub_add_cancel]

section Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem singleIdentity_77 (a b : Fin n → V →L[ℂ] V) : ∃ Φ : ((Fin n → ℂ) →L[ℝ] V) →L[ℝ] V, ∀ D, Φ D =
    ∑ j, a j ((1 / 2 : ℂ) • (D (Pi.single j 1) - I • D (Pi.single j I))) +
      ∑ j, b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))) := by
  refine ⟨∑ j, (a j).restrictScalars ℝ ∘L ((1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ V (Pi.single j 1 : Fin n → ℂ) -
      I • ContinuousLinearMap.apply ℝ V (Pi.single j I : Fin n → ℂ))) +
    ∑ j, (b j).restrictScalars ℝ ∘L ((1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ V (Pi.single j 1 : Fin n → ℂ) +
      I • ContinuousLinearMap.apply ℝ V (Pi.single j I : Fin n → ℂ))), fun D => ?_⟩
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  rfl

theorem existsContinuousLinearMapRestrict (i : (Fin n → ℂ) →L[ℝ] V →L[ℂ] V) : ∃ ι : (Fin n → ℂ) →L[ℝ] V →L[ℝ] V, ∀ z v, ι z v = i z v :=
  ⟨ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ ∘L i, fun _ _ => rfl⟩

theorem existsLinearMapMkContinuous (q : V →L⋆[ℂ] V →L[ℂ] ℂ) : ∃ B : V →L[ℝ] V →L[ℝ] ℂ, ∀ u v, B u v = q u v := by
  have hs : ∀ (r : ℝ) (u : V), r • u = (r : ℂ) • u := fun r u => rfl
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v => q u v) (fun u u' v => by simp) (fun r u v => ?_)
    (fun u v v' => by simp) (fun r u v => ?_)) ‖q‖ fun u v => q.le_opNorm₂ u v, fun u v => rfl⟩
  · rw [hs, map_smulₛₗ, Complex.conj_ofReal]
    rfl
  · rw [hs, map_smul]
    rfl

end Complex

end ProjectiveVarieties.Hodge.FullCondition
