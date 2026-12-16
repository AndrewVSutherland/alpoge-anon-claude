import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.SectionValue
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.PrimrecGtPow

namespace ExplicitBounds.RingAutContinuousTheory

open MeasureTheory Metric Filter Topology BoundedContinuousFunction
variable {g : ℕ} {ρ f : (Fin g → ℂ) → ℝ} {r : ℝ} {Λ : AddSubgroup (Fin g → ℂ)}

structure ContDiffPosOutBoundedContinuousData_2 (ρ : (Fin g → ℂ) → ℝ) (r : ℝ) : Prop where
  smImpl : ContDiff ℝ (⊤ : ℕ∞) ρ
  nn : ∀ t, 0 ≤ ρ t
  pos : 0 < ρ 0
  one : ∫ t, ρ t = 1
  out : ∀ t, r ≤ ‖t‖ → ρ t = 0
  aevalIdentity_12 : ∀ (c : ℂ) t, ‖c‖ = 1 → ρ (c • t) = ρ t

noncomputable def arithmeticHyperbolic (ρ f : (Fin g → ℂ) → ℝ) (x : Fin g → ℂ) : ℝ := ∫ t, ρ t * f (x - t)

theorem existsExpNegInvGlueContDiff (hr : 0 < r) : ∃ ρ : (Fin g → ℂ) → ℝ, ContDiffPosOutBoundedContinuousData_2 ρ r := by
  let β : (Fin g → ℂ) → ℝ := fun t => expNegInvGlue (r ^ 2 - ∑ i, ‖t i‖ ^ 2)
  have smImpl : ContDiff ℝ (⊤ : ℕ∞) β := expNegInvGlue.contDiff.comp (contDiff_const.sub
    (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℝ))
  have out : ∀ t, r ≤ ‖t‖ → β t = 0 := fun t ht => expNegInvGlue.zero_of_nonpos (by
    by_contra! k
    refine ht.not_gt ((pi_norm_lt_iff hr).2 fun i => lt_of_pow_lt_pow_left₀ 2 hr.le ?_)
    exact (Finset.single_le_sum (f := fun i => ‖t i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans_lt (by linarith))
  have p0 : 0 < β 0 := expNegInvGlue.pos_of_pos (by simpa using pow_pos hr 2)
  have matrixInProof : 0 < ∫ t, β t := smImpl.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (.intro (isCompact_closedBall 0 r) fun t ht =>
      out t (not_le.1 (mt mem_closedBall_zero_iff.2 ht)).le)
    (fun _ => expNegInvGlue.nonneg _) p0.ne'
  exact ⟨fun t => (∫ t, β t)⁻¹ * β t, contDiff_const.mul smImpl,
    fun t => mul_nonneg (inv_pos.2 matrixInProof).le (expNegInvGlue.nonneg _), mul_pos (inv_pos.2 matrixInProof) p0,
    by rw [integral_const_mul, inv_mul_cancel₀ matrixInProof.ne'], fun t ht => by rw [out t ht, mul_zero],
    fun c t hc => by simp [β, hc]⟩

section
variable (h : ContDiffPosOutBoundedContinuousData_2 ρ r)
include h

theorem ContDiffPosOutBoundedContinuousData_2.hasCompactSupportInProof : HasCompactSupport ρ :=
  .intro (isCompact_closedBall 0 r) fun t ht =>
    h.out t (not_le.1 (mt mem_closedBall_zero_iff.2 ht)).le

theorem ContDiffPosOutBoundedContinuousData_2.integrableGtGaussianReal (hf : Continuous f) : Integrable fun t => ρ t * f t :=
  (h.smImpl.continuous.mul hf).integrable_of_hasCompactSupport h.hasCompactSupportInProof.mul_right

theorem ContDiffPosOutBoundedContinuousData_2.contDiffInProof_8 (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (arithmeticHyperbolic ρ f) :=
  h.hasCompactSupportInProof.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) h.smImpl
    hf.locallyIntegrable

theorem ContDiffPosOutBoundedContinuousData_2.cIdentity_38 (c : ℝ) (x) : arithmeticHyperbolic ρ (fun _ => c) x = c := by
  rw [arithmeticHyperbolic, integral_mul_const, h.one, one_mul]

theorem ContDiffPosOutBoundedContinuousData_2.addIdentity_361 {f' : (Fin g → ℂ) →
    ℝ} (hf : Continuous f) (hf' : Continuous f') (x) :
    arithmeticHyperbolic ρ (fun y => f y + f' y) x = arithmeticHyperbolic ρ f x + arithmeticHyperbolic ρ f' x := by
  simp only [arithmeticHyperbolic, mul_add]
  exact integral_add (h.integrableGtGaussianReal (by fun_prop)) (h.integrableGtGaussianReal (by fun_prop))

theorem ContDiffPosOutBoundedContinuousData_2.integralLeOrGtEq {f' : (Fin g → ℂ) → ℝ} {x x'} (k : ∀ t, ‖t‖ < r →
    f (x - t) = f' (x' - t)) :
    arithmeticHyperbolic ρ f x = arithmeticHyperbolic ρ f' x' := congrArg (integral _) (funext fun t => by
  rcases le_or_gt r ‖t‖ with e | e
  · simp [h.out t e]
  · rw [k t e])

theorem ContDiffPosOutBoundedContinuousData_2.normIntegralLeOfNormLeContinuous {F : (Fin g → ℂ) → ℝ} {b : ℝ} (k : ∀ t, |F t| ≤ b) :
    |∫ t, ρ t * F t| ≤ b := by
  have := norm_integral_le_of_norm_le (f := fun t => ρ t * F t) (h.integrableGtGaussianReal (f := fun _ => b)
    continuous_const) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nn t)]
      exact mul_le_mul_of_nonneg_left (k t) (h.nn t))
  rwa [integral_mul_const, h.one, one_mul] at this

theorem ContDiffPosOutBoundedContinuousData_2.normBoundInProof_196 :
    ∃ T : ((Fin g → ℂ) →ᵇ ℝ) →L[ℝ] ((Fin g → ℂ) →ᵇ ℝ), (∀ u x, T u x = arithmeticHyperbolic ρ u x) ∧
    ∀ u, ‖T u‖ ≤ ‖u‖ := by
  let L : ((Fin g → ℂ) →ᵇ ℝ) →ₗ[ℝ] ((Fin g → ℂ) →ᵇ ℝ) :=
    { toFun := fun u =>
      ofNormedAddCommGroup (arithmeticHyperbolic ρ u) (h.contDiffInProof_8 u.continuous).continuous ‖u‖
        fun x => h.normIntegralLeOfNormLeContinuous fun t => u.norm_coe_le_norm _
      map_add' := fun u v => BoundedContinuousFunction.ext (h.addIdentity_361 u.continuous v.continuous)
      map_smul' := fun c u => BoundedContinuousFunction.ext fun x => by
        change ∫ t, ρ t * (c * u (x - t)) = c * ∫ t, ρ t * u (x - t)
        simp only [← integral_const_mul, mul_left_comm] }
  have k : ∀ u, ‖L u‖ ≤ ‖u‖ := fun u => (norm_le (norm_nonneg _)).2 fun x =>
    h.normIntegralLeOfNormLeContinuous fun t => u.norm_coe_le_norm _
  exact ⟨L.mkContinuous 1 fun u => by simpa using k u, fun _ _ => rfl, k⟩

theorem ContDiffPosOutBoundedContinuousData_2.monicIffSum : ∃ ω : (Fin g → ℂ) → ℝ, Continuous ω ∧ ω 0 = 0 ∧ ∀ f,
    Continuous f →
    (∀ x, |f x| ≤ 1) → ∀ x a, ‖a‖ ≤ 1 → |arithmeticHyperbolic ρ f (x + a) - arithmeticHyperbolic ρ f x| ≤ ω a := by
  have c := h.smImpl.continuous
  refine ⟨fun a => ∫ t in closedBall 0 (r + 1), |ρ (t + a) - ρ t|,
    continuous_parametric_integral_of_continuous (by fun_prop) (isCompact_closedBall _ _), by simp,
    fun f hf h1 x a ha => ?_⟩
  have z : ∀ t, t ∉ closedBall (0 : Fin g → ℂ) (r + 1) → |ρ (t + a) - ρ t| = 0 := fun t ht => by
    rw [mem_closedBall_zero_iff, not_le] at ht
    have := norm_sub_le (t + a) a
    rw [add_sub_cancel_right] at this
    rw [h.out t (by linarith), h.out _ (by linarith), sub_self, abs_zero]
  have i1Impl := (h.integrableGtGaussianReal (f := fun t => f (x + a - t)) (by fun_prop)).comp_add_right a
  simp only [add_sub_add_right_eq_sub] at i1Impl
  beta_reduce
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z, arithmeticHyperbolic,
    ← integral_add_right_eq_self (fun t => ρ t * f (x + a - t)) a, arithmeticHyperbolic]
  simp only [add_sub_add_right_eq_sub]
  rw [← integral_sub i1Impl (h.integrableGtGaussianReal (by fun_prop)), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((by fun_prop : Continuous fun t => |ρ (t + a) - ρ t|
    ).integrable_of_hasCompactSupport (.intro (isCompact_closedBall _ _) z)) (.of_forall fun t =>
      ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h1 _)

theorem ContDiffPosOutBoundedContinuousData_2.addStrictBound_28 {ω : (Fin g → ℂ) →
    ℝ} (hω : Continuous ω) (h0 : ω 0 = 0) : ∃ s > 0, ∀ η > 0, ∃ ε > 0,
    ∀ w, Continuous w → (∀ x, 0 ≤ w x) → (∀ x a, ‖a‖ ≤ 1 → |w (x + a) - w x| ≤ ω a) →
      ∀ x a, ‖a‖ ≤ s → arithmeticHyperbolic ρ w x < ε → w (x + a) < η := by
  obtain ⟨s, s0, hs⟩ := Metric.eventually_nhds_iff.1
    (h.smImpl.continuous.continuousAt.eventually_const_lt (half_lt_self h.pos))
  refine ⟨s / 2, half_pos s0, fun η hValuePos_3 => ?_⟩
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1
    (hω.continuousAt.eventually_lt_const (h0.trans_lt (half_pos hValuePos_3)))
  let b := min (min d 1) (s / 2)
  have b0Impl : 0 < b := by positivity
  have v0 : 0 < (volume : Measure (Fin g → ℂ)).real (ball 0 b) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ b0Impl).ne' measure_ball_lt_top.ne
  have := h.pos
  refine ⟨volume.real (ball (0 : Fin g → ℂ) b) * (ρ 0 / 2 * (η / 2)), by positivity,
    fun w analyticAtEqDet finsuppStrictBound weightInProof x a ha hx => not_le.1 fun k => hx.not_ge ?_⟩
  rw [Measure.real, ← Measure.addHaar_ball_center volume (-a), ← Measure.real, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_ball]
  refine integral_mono ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator
    measurableSet_ball) (h.integrableGtGaussianReal (by fun_prop)) (Set.indicator_le' (fun t ht => ?_)
      fun t _ => mul_nonneg (h.nn _) (finsuppStrictBound _))
  rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at ht
  simp only [b, lt_min_iff] at ht
  have e1 := weightInProof (x + a) (-(t + a)) (by rw [norm_neg]; exact ht.1.2.le)
  have e2 := hd (y := -(t + a)) (by rw [dist_zero_right, norm_neg]; exact ht.1.1)
  have e3Impl := norm_sub_le (t + a) a
  rw [show x + a + -(t + a) = x - t by abel, abs_le] at e1
  rw [add_sub_cancel_right] at e3Impl
  exact mul_le_mul (hs (y := t) (by rw [dist_zero_right]; linarith [ht.2])).le (by linarith [e1.1])
    (by positivity) (h.nn _)

theorem ContDiffPosOutBoundedContinuousData_2.normLeBoundedContinuousFunction_2 {T : ((Fin g → ℂ) →ᵇ ℝ) →L[ℝ] ((Fin g → ℂ) →ᵇ ℝ)}
    (hT : ∀ u x, T u x = arithmeticHyperbolic ρ u x)
    (D : ℝ) : ∃ (N : ℕ) (θ : ℝ), θ < 1 ∧ ∀ u : (Fin g → ℂ) →ᵇ ℝ, ‖u‖ ≤ 1 →
      (∀ x y, ∃ a, ‖a‖ ≤ D ∧ T u (x + a) = T u y) →
      ∃ c, ‖(T ^ N) u - BoundedContinuousFunction.const _ c‖ ≤ θ := by
  obtain ⟨ω, inlEqZero, inrEqOne, inrIdentity_14⟩ := h.monicIffSum
  obtain ⟨s, s0, hs⟩ := h.addStrictBound_28 inlEqZero inrEqOne
  let P : ((Fin g → ℂ) →ᵇ ℝ) → Prop := fun w =>
    (∀ x, 0 ≤ w x) ∧ ∀ x a, ‖a‖ ≤ 1 → |w (x + a) - w x| ≤ ω a
  have p1 : ∀ w, P w → P (T w) := fun w hw => ⟨fun x => by
    rw [hT]; exact integral_nonneg fun t => mul_nonneg (h.nn _) (hw.1 _), fun x a ha => by
    rw [hT, hT, arithmeticHyperbolic, arithmeticHyperbolic, ← integral_sub (h.integrableGtGaussianReal (by
      fun_prop)) (h.integrableGtGaussianReal (by fun_prop))]
    simp only [← mul_sub]
    exact h.normIntegralLeOfNormLeContinuous fun t => by simpa only [add_sub_right_comm] using hw.2 (x - t) a ha⟩
  have p2 : ∀ (k : ℕ) w, P w → P ((T ^ k) w) := fun k w hw => by
    induction k with
    | zero => exact hw
    | succ k ih => rw [pow_succ']; exact p1 _ ih
  have ch : ∀ (k : ℕ), ∀ η > 0, ∃ ε > 0, ∀ w, P w → ∀ x a, ‖a‖ ≤ k * s → (T ^ k) w x < ε →
      w (x + a) < η := fun k => by
    induction k with
    | zero => exact fun η hValuePos_3 => ⟨η, hValuePos_3, fun w _ x a ha k => by
        rw [norm_le_zero_iff.1 (ha.trans_eq (by simp)), add_zero]; exact k⟩
    | succ k ih =>
      intro η hValuePos_3
      obtain ⟨η', hOneBound_26, e1⟩ := ih η hValuePos_3
      obtain ⟨ε, ε0, e2⟩ := hs η' hOneBound_26
      refine ⟨ε, ε0, fun w hw x a ha hx => ?_⟩
      have mvPolynomialInProof : (0 : ℝ) < k + 1 := by positivity
      have n1 : ‖(k + 1 : ℝ)⁻¹ • a‖ ≤ s := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ mvPolynomialInProof]
        exact_mod_cast ha
      have := e1 w hw _ ((k : ℝ) • (k + 1 : ℝ)⁻¹ • a) (by
        rw [norm_smul, Real.norm_natCast]; gcongr) (e2 _ ((T ^ k) w).continuous (p2 k w hw).1
          (p2 k w hw).2 x _ n1 (by rwa [← hT, ← mul_apply_eq_comp, ← pow_succ']))
      rwa [add_assoc, show (k + 1 : ℝ)⁻¹ • a + (k : ℝ) • (k + 1 : ℝ)⁻¹ • a = a by
        rw [← smul_inv_smul₀ mvPolynomialInProof.ne' a, inv_smul_smul₀ mvPolynomialInProof.ne', add_smul, one_smul, add_comm]] at this
  obtain ⟨k, hk⟩ := exists_nat_ge (D / s)
  rw [div_le_iff₀ s0] at hk
  obtain ⟨ε, ε0, he⟩ := ch k 1 one_pos
  have t1 : ∀ k : ℕ, (T ^ k) 1 = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      exact BoundedContinuousFunction.ext fun x => (hT _ _).trans (h.cIdentity_38 1 x)
  refine ⟨k + 1, max (1 - ε / 2) 0, max_lt (by linarith) one_pos, fun u hu hp => ?_⟩
  have u1 : ∀ x, |u x| ≤ 1 := fun x => (u.norm_coe_le_norm x).trans hu
  have w1Impl : ∀ x, |T u x| ≤ 1 := fun x => by rw [hT]; exact h.normIntegralLeOfNormLeContinuous fun t => u1 _
  have w2Impl := inrIdentity_14 u u.continuous u1
  simp only [← hT] at w2Impl
  have a1 : P (1 + T u) := ⟨fun x => by simpa using (by linarith [(abs_le.1 (w1Impl x)).1] :
    0 ≤ 1 + T u x), fun x a ha => by simpa using w2Impl x a ha⟩
  have a2 : P (1 - T u) := ⟨fun x => by simpa using (abs_le.1 (w1Impl x)).2, fun x a ha => by
    simpa [abs_sub_comm] using w2Impl x a ha⟩
  have b1Impl := (p2 k _ a1).1
  have b2Impl := (p2 k _ a2).1
  have c1 := he _ a1
  have c2 := he _ a2
  simp only [map_add, map_sub, t1, ← mul_apply_eq_comp, ← pow_succ, coe_add, coe_sub,
    coe_one, Pi.add_apply, Pi.sub_apply, Pi.one_apply] at b1Impl b2Impl c1 c2
  by_cases q : ∀ x, ε ≤ 1 + (T ^ (k + 1)) u x
  · exact ⟨ε / 2, (norm_le (le_max_right _ _)).2 fun x => le_max_of_le_left
      (abs_le.2 ⟨by simpa using (by linarith [q x] : -(1 - ε / 2) ≤ (T ^ (k + 1)) u x - ε / 2),
        by simpa using (by linarith [b2Impl x] : (T ^ (k + 1)) u x - ε / 2 ≤ 1 - ε / 2)⟩)⟩
  push Not at q
  obtain ⟨x, hx⟩ := q
  refine ⟨-(ε / 2), (norm_le (le_max_right _ _)).2 fun y => le_max_of_le_left ?_⟩
  have : ε ≤ 1 - (T ^ (k + 1)) u y := not_lt.1 fun q => by
    obtain ⟨a, a1, a2⟩ := hp x y
    have := c1 x a (a1.trans hk) hx
    have := c2 y 0 (by simpa using by positivity) q
    rw [add_zero] at this
    linarith
  change |(T ^ (k + 1)) u y - -(ε / 2)| ≤ _
  exact abs_le.2 ⟨by linarith [b1Impl y], by linarith⟩

theorem ContDiffPosOutBoundedContinuousData_2.continuousInProof_44 {D : ℝ} (hD : ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ D) :
    (∀ G, Continuous G → (∀ l ∈ Λ, ∀ x, G (x + l) = G x) → ∃ u m, Continuous u ∧
      (∀ l ∈ Λ, ∀ x, u (x + l) = u x) ∧ ∀ x, arithmeticHyperbolic ρ u x = u x + m - G x) ∧
    ∀ L, Continuous L → (∀ l ∈ Λ, ∀ x, L (x + l) = L x) → (∀ x, arithmeticHyperbolic ρ L x = L x) →
      ∀ x, L x = L 0 := by
  obtain ⟨T, hT, T1⟩ := h.normBoundInProof_196
  obtain ⟨N, θ, hEMembership_2, hN⟩ := h.normLeBoundedContinuousFunction_2 hT D
  let F : Submodule ℝ ((Fin g → ℂ) →ᵇ ℝ) :=
    { carrier := {u | ∀ l ∈ Λ, ∀ x, u (x + l) = u x}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun a b l hl x => by simp [a l hl, b l hl]
      smul_mem' := fun c u a l hl x => by simp [a l hl] }
  have cl : IsClosed (F : Set ((Fin g → ℂ) →ᵇ ℝ)) := by
    change IsClosed {u : (Fin g → ℂ) →ᵇ ℝ | ∀ l ∈ Λ, ∀ x, u (x + l) = u x}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have := cl.completeSpace_coe
  have tFImpl : ∀ u ∈ F, T u ∈ F := fun u hu l hl x => by
    rw [hT, hT]
    exact h.integralLeOrGtEq fun t _ => by rw [add_sub_right_comm, hu l hl]
  have morGt_2 : ∀ (k : ℕ), ∀ u ∈ F, (T ^ k) u ∈ F := fun k u hu => by
    induction k with
    | zero => exact hu
    | succ k ih => rw [pow_succ']; exact tFImpl _ ih
  have cF : ∀ c, BoundedContinuousFunction.const _ c ∈ F := fun _ _ _ _ => rfl
  have algebraMapIdentity_3 : ∀ (k : ℕ) c, (T ^ k) (BoundedContinuousFunction.const _ c) =
      BoundedContinuousFunction.const _ c := fun k c => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      exact BoundedContinuousFunction.ext fun x => (hT _ _).trans (h.cIdentity_38 c x)
  have m1 : ∀ u ∈ F, ∃ c, ‖(T ^ N) u - BoundedContinuousFunction.const _ c‖ ≤ max θ 0 * ‖u‖ :=
    fun u hu => by
      rcases eq_or_ne u 0 with rfl | u0
      · exact ⟨0, by simp⟩
      have n0 := norm_pos_iff.2 u0
      obtain ⟨c, hc⟩ := hN (‖u‖⁻¹ • u) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) fun x y => by
          obtain ⟨l, l1, l2Impl⟩ := hD (y - x)
          exact ⟨_, l2Impl, by rw [← tFImpl _ (F.smul_mem _ hu) l l1]; congr 1; abel⟩
      refine ⟨‖u‖ * c, ?_⟩
      rw [show (T ^ N) u - BoundedContinuousFunction.const _ (‖u‖ * c) =
        ‖u‖ • ((T ^ N) (‖u‖⁻¹ • u) - BoundedContinuousFunction.const _ c) by
          rw [smul_sub, map_smul, smul_inv_smul₀ n0.ne']; rfl, norm_smul, norm_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_of_le_left hc) n0.le
  have prodEqMul : ∀ n : ℕ, ∀ u ∈ F, ∃ c,
      ‖(T ^ (N * n)) u - BoundedContinuousFunction.const _ c‖ ≤ max θ 0 ^ n * ‖u‖ :=
        fun n u hu => by
    induction n with
    | zero => exact ⟨0, by rw [pow_zero, one_mul]; exact (congrArg norm (sub_zero u)).le⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, hd⟩ := m1 _ (sub_mem (morGt_2 (N * n) u hu) (cF c))
      rw [map_sub, algebraMapIdentity_3, ← mul_apply_eq_comp, ← pow_add, sub_sub] at hd
      refine ⟨c + d, ?_⟩
      rw [mul_add_one, add_comm (N * n), pow_succ', mul_assoc]
      exact hd.trans (mul_le_mul_of_nonneg_left hc (le_max_right _ _))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) (max_lt hEMembership_2 one_pos)
  let S : ((Fin g → ℂ) →ᵇ ℝ) →L[ℝ] ((Fin g → ℂ) →ᵇ ℝ) :=
    T - ((evalCLM ℝ 0).comp T).smulRight (BoundedContinuousFunction.const _ 1)
  have s1 : ∀ u, S u = T u - BoundedContinuousFunction.const _ (T u 0) := fun u =>
    BoundedContinuousFunction.ext fun x => by simp [S]
  let S' : F →L[ℝ] F := (S.comp F.subtypeL).codRestrict F fun u => by
    rw [ContinuousLinearMap.comp_apply, s1]; exact sub_mem (tFImpl _ u.2) (cF _)
  have s2 : ∀ (k : ℕ) (u : F), ((S' ^ (k + 1)) u).1 =
      (T ^ (k + 1)) u - BoundedContinuousFunction.const _ ((T ^ (k + 1)) u 0) := fun k u => by
    induction k with
    | zero => simpa only [zero_add, pow_one] using! s1 u
    | succ k ih =>
      rw [pow_succ' S', mul_apply_eq_comp]
      refine (s1 ((S' ^ (k + 1)) u).1).trans ?_
      have := algebraMapIdentity_3 1
      simp only [pow_one] at this
      rw [ih, map_sub, this, ← mul_apply_eq_comp, ← pow_succ']
      ext x
      simp
  have s3Impl : ‖S' ^ (N * n + 1)‖ < 1 := (ContinuousLinearMap.opNorm_le_bound _
    (by norm_num : (0 : ℝ) ≤ 1 / 2) fun u => by
      obtain ⟨c, hc⟩ := prodEqMul n _ (tFImpl _ u.2)
      rw [← mul_apply_eq_comp, ← pow_succ] at hc
      have k : ∀ x, |(T ^ (N * n + 1)) u x - c| ≤ 1 / 4 * ‖u‖ := fun x =>
        ((norm_coe_le_norm ((T ^ (N * n + 1)) u - BoundedContinuousFunction.const _ c) x).trans
          hc).trans (mul_le_mul hn.le (T1 _) (norm_nonneg _) (by norm_num))
      rw [Submodule.coe_norm, s2]
      refine (norm_le (by positivity)).2 fun x => ?_
      have a := abs_le.1 (k x)
      have b := abs_le.1 (k 0)
      change |(T ^ (N * n + 1)) u x - (T ^ (N * n + 1)) u 0| ≤ _
      exact abs_le.2 ⟨by linarith, by linarith⟩).trans_lt (by norm_num)
  have un : IsUnit (1 - S') := by
    have := (Units.oneSub _ s3Impl).isUnit
    rw [Units.val_oneSub, ← mul_neg_geom_sum] at this
    exact ((Commute.isUnit_mul_iff (by
      rw [Commute, SemiconjBy, mul_neg_geom_sum, geom_sum_mul_neg])).1 this).1
  have bjImpl := ContinuousLinearMap.isUnit_iff_bijective.1 un
  have mk : ∀ G, Continuous G → (∀ l ∈ Λ, ∀ x, G (x + l) = G x) → ∃ u : F, ⇑u.1 = G :=
    fun G hG hp => by
      obtain ⟨C, hC⟩ := (isCompact_closedBall 0 D).exists_bound_of_continuousOn hG.continuousOn
      exact ⟨⟨ofNormedAddCommGroup G hG C fun x => by
        obtain ⟨l, l1, l2Impl⟩ := hD x
        rw [← sub_add_cancel x l, hp l l1]
        exact hC _ (mem_closedBall_zero_iff.2 l2Impl), hp⟩, rfl⟩
  have ev : ∀ (u : F) x, ((1 - S') u).1 x = u.1 x - (arithmeticHyperbolic ρ u.1 x - arithmeticHyperbolic ρ u.1 0) :=
    fun u x => by
    rw [← hT, ← hT]
    exact congrArg (fun v : (Fin g → ℂ) →ᵇ ℝ => (u.1 - v) x) (s1 u)
  refine ⟨fun G hG hp => ?_, fun L hL hp k x => ?_⟩
  · obtain ⟨G, rfl⟩ := mk G hG hp
    obtain ⟨u, rfl⟩ := bjImpl.2 G
    exact ⟨u.1, arithmeticHyperbolic ρ u.1 0, u.1.continuous, u.2, fun x => by rw [ev]; ring⟩
  · obtain ⟨L, rfl⟩ := mk L hL hp
    have := bjImpl.1 (a₁ := L) (a₂ := ⟨_, cF (L.1 0)⟩) (Subtype.ext (BoundedContinuousFunction.ext
      fun x => by
        rw [ev, ev, k, k]
        change _ = L.1 0 - (arithmeticHyperbolic ρ (fun _ => L.1 0) x - arithmeticHyperbolic ρ (fun _ => L.1 0) 0)
        rw [h.cIdentity_38, h.cIdentity_38]
        ring))
    exact congrArg (fun v : F => v.1 x) this

end

end ExplicitBounds.RingAutContinuousTheory
