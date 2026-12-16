import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace continuousHyperbolic

open Hyperbolic (Space detIdentity fderivInProof endInProof_2 IsOpenContDiffOnCondition)
open Filter Topology Metric
open scoped ContDiff

theorem contDiffGt {ι : Type} [Fintype ι] {r : ℕ∞ω} : ContDiff ℝ r (detIdentity : (ι → ℂ) → ℝ) := by
  show ContDiff ℝ r (fun v : ι → ℂ => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem valueNonneg_9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem addIdentity_29 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    fderivInProof (f + g) y v = fderivInProof f y v + fderivInProof g y v := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have logHeightLeFinrank : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hz1Impl hz2
    exact fderiv_add (hz1Impl.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
    rw [logHeightLeFinrank.fderiv_eq]; exact fderiv_add hf1 hg1
  unfold fderivInProof
  rw [h2]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

theorem fderivEqDetIdentity (hL : SpaceContDiffAtCondition) {m j : ℕ} {H : Space m → Space j} {q : Space m}
    (hH : AnalyticAt ℂ H q)
    (v : Space m) : fderivInProof (detIdentity ∘ H) q v = detIdentity (fderiv ℂ H q v) := by
  rw [hL.2.1 (Space m) (Space j) detIdentity H q v contDiffGt.contDiffAt hH]
  exact (hL.2.2.2 j (H q) (fderiv ℂ H q v)).1

theorem derivEqPow {y : ℝ} (hy : y < 1) :
    deriv (fun x : ℝ => (1 - x)⁻¹) y = ((1 - y) ^ 2)⁻¹ := by
  have hNeInProof : (1 : ℝ) - y ≠ 0 := by linarith
  have h := ((hasDerivAt_id y).const_sub 1).inv hNeInProof
  rw [show (fun x : ℝ => (1 - x)⁻¹) = (fun x => 1 - id x)⁻¹ from rfl, h.deriv]
  simp

theorem derivNonneg {y : ℝ} (hy : y < 1) :
    0 ≤ deriv (deriv fun x : ℝ => (1 - x)⁻¹) y := by
  have logHeightLeFinrank : deriv (fun x : ℝ => (1 - x)⁻¹) =ᶠ[𝓝 y] fun x => ((1 - x) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds hy] with x hx using derivEqPow hx
  have hNeInProof : ((1 : ℝ) - y) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have h := (((hasDerivAt_id y).const_sub 1).pow 2).inv hNeInProof
  rw [logHeightLeFinrank.deriv_eq, show (fun x : ℝ => ((1 - x) ^ 2)⁻¹) = ((fun x => 1 - id x) ^ 2)⁻¹ from rfl,
    h.deriv]
  have hpos : 0 < 1 - y := by linarith
  simp only [id]
  apply div_nonneg _ (by positivity)
  norm_num
  nlinarith [hpos]

theorem detIdentityDistinct (hL : SpaceContDiffAtCondition) {m k : ℕ} {g : Space m → ℂ}
    {F : Space m → Space k}
    (hg : Continuous g) (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q)
    (analyticAtInProof_74 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q) :
    IsOpenContDiffOnCondition {q | g q ≠ 0 ∧ detIdentity (F q) < 1} := by
  set Ω := {q | g q ≠ 0 ∧ detIdentity (F q) < 1} with mvPowerSeriesPderiv
  set G : Space m → Space (m + 1) := fun q => Fin.cons (g q)⁻¹ q with hG
  set χ : ℝ → ℝ := fun x => (1 - x)⁻¹ with hχ
  have encodeInProof_10 : ∀ q, g q ≠ 0 → AnalyticAt ℂ G q := by
    intro q hq
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact (hgA q hq).inv hq
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
  have hasCompactSupportInProof_8 : ∀ x : ℝ, x < 1 → ContDiffAt ℝ ∞ χ x := fun x hx =>
    (contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith)
  have hAddSubgroupDistinct : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (detIdentity ∘ G) q := fun q hq =>
    contDiffGt.contDiffAt.comp q (((encodeInProof_10 q hq).contDiffAt).restrict_scalars ℝ)
  have hAddBound_16 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (detIdentity ∘ F) q := fun q hq =>
    contDiffGt.contDiffAt.comp q (((analyticAtInProof_74 q hq).contDiffAt).restrict_scalars ℝ)
  have hρ : ∀ q ∈ Ω, ContDiffAt ℝ ∞ (detIdentity ∘ G + χ ∘ (detIdentity ∘ F)) q := fun q hq =>
    (hAddSubgroupDistinct q hq.1).add ((hasCompactSupportInProof_8 _ hq.2).comp q (hAddBound_16 q hq.1))
  have hInvPosIdentity_2 : ∀ x : ℝ, x < 1 → 0 < χ x := fun x hx => inv_pos.mpr (by linarith)
  have hDetIdentityIdentity : ∀ q, detIdentity (G q) = ‖(g q)⁻¹‖ ^ 2 + detIdentity q := fun q => by
    simp only [hG, detIdentity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hFc : ∀ q, g q ≠ 0 → ContinuousAt (fun z => detIdentity (F z)) q := fun q hq =>
    (contDiffGt (r := 0)).continuous.continuousAt.comp (analyticAtInProof_74 q hq).continuousAt
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have h1 : ∀ᶠ z in 𝓝 q, g z ≠ 0 := hg.continuousAt.eventually_ne hq.1
    have h2 : ∀ᶠ z in 𝓝 q, detIdentity (F z) < 1 := (hFc q hq.1).eventually_lt continuousAt_const hq.2
    filter_upwards [h1, h2] with z hz1Impl hz2
    exact ⟨hz1Impl, hz2⟩
  refine ⟨hopen, detIdentity ∘ G + χ ∘ (detIdentity ∘ F), fun q hq => (hρ q hq).contDiffWithinAt, ?_, ?_⟩
  · intro q hq v
    have hByIdentity_153 : (2 : ℕ∞ω) ≤ ∞ := by
      simp
    have hc2Impl : ContDiffAt ℝ 2 (χ ∘ (detIdentity ∘ F)) q :=
      ((hasCompactSupportInProof_8 _ hq.2).comp q (hAddBound_16 q hq.1)).of_le hByIdentity_153
    rw [addIdentity_29 ((hAddSubgroupDistinct q hq.1).of_le hByIdentity_153) hc2Impl,
      fderivEqDetIdentity hL (encodeInProof_10 q hq.1),
      hL.2.2.1 (Space m) χ (detIdentity ∘ F) q v ((hAddBound_16 q hq.1).of_le hByIdentity_153)
        ((hasCompactSupportInProof_8 _ hq.2).of_le hByIdentity_153),
      fderivEqDetIdentity hL (analyticAtInProof_74 q hq.1)]
    have hd1Impl : 0 ≤ deriv χ ((detIdentity ∘ F) q) := by
      rw [Function.comp_apply, hχ, derivEqPow hq.2]; positivity
    have hd2Impl := derivNonneg hq.2
    have := valueNonneg_9 (fderiv ℂ G q v)
    have := valueNonneg_9 (fderiv ℂ F q v)
    have : 0 ≤ deriv χ ((detIdentity ∘ F) q) * detIdentity (fderiv ℂ F q v) := mul_nonneg hd1Impl (valueNonneg_9 _)
    have hAevalNeRightNeZeroOfMul : 0 ≤ deriv (deriv χ) ((detIdentity ∘ F) q) := by
      rw [Function.comp_apply, hχ]; exact hd2Impl
    exact add_nonneg (valueNonneg_9 _)
      (add_nonneg (mul_nonneg hd1Impl (valueNonneg_9 _)) (mul_nonneg hAevalNeRightNeZeroOfMul (sq_nonneg _)))
  · intro c
    have hbig : ∀ y ∈ Ω, (detIdentity ∘ G + χ ∘ (detIdentity ∘ F)) y ≤ c →
        detIdentity y ≤ c ∧ 1 ≤ c * ‖g y‖ ^ 2 ∧ c * detIdentity (F y) ≤ c - 1 := by
      intro y hy aevalInProof_88
      simp only [Pi.add_apply, Function.comp_apply, hDetIdentityIdentity] at aevalInProof_88
      have hx0 := valueNonneg_9 (F y)
      have h1x : 0 < 1 - detIdentity (F y) := by linarith [hy.2]
      have hEqInProof_49 : χ (detIdentity (F y)) * (1 - detIdentity (F y)) = 1 := by
        simp only [hχ]; exact inv_mul_cancel₀ h1x.ne'
      have hValueEqZero_20 := hInvPosIdentity_2 _ hy.2
      have hGPos : 0 < ‖g y‖ ^ 2 := by have := norm_pos_iff.mpr hy.1; positivity
      have hPlaceIdentity_4 : ‖(g y)⁻¹‖ ^ 2 * ‖g y‖ ^ 2 = 1 := by
        rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ hGPos.ne'
      have hValuationIdentityIdentity_3 : 0 ≤ ‖(g y)⁻¹‖ ^ 2 := by positivity
      have hy0 := valueNonneg_9 y
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    by_cases hc : c < 1
    · convert isCompact_empty
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      by_contra hle
      push Not at hle
      obtain ⟨h1, h2, h3⟩ := hbig y hy hle
      nlinarith [valueNonneg_9 (F y), valueNonneg_9 y, sq_nonneg ‖g y‖]
    push Not at hc
    set K0 := {q : Space m | detIdentity q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with spaceDetIdentity
    have hK0 : IsClosed K0 :=
      (isClosed_le (contDiffGt (r := 0)).continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
    have hContDiffAt_2 : ∀ q ∈ K0, g q ≠ 0 := fun q hq h => by
      have := hq.2
      rw [h, norm_zero] at this
      norm_num at this
    set K := K0 ∩ (fun z => detIdentity (F z)) ⁻¹' {x | c * x ≤ c - 1} with hLogIdentity_4
    have hK : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed
      (fun q hq => (hFc q (hContDiffAt_2 q hq)).continuousWithinAt) hK0
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    have hKInclusion_2 : K ⊆ Ω := fun q hq => ⟨hContDiffAt_2 q hq.1, by
      have h := hq.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h
      nlinarith⟩
    have hS : {y ∈ Ω | (detIdentity ∘ G + χ ∘ (detIdentity ∘ F)) y ≤ c} =
        K ∩ (detIdentity ∘ G + χ ∘ (detIdentity ∘ F)) ⁻¹' Set.Iic c := by
      ext y
      constructor
      · rintro ⟨hy, aevalInProof_88⟩
        obtain ⟨h1, h2, h3⟩ := hbig y hy aevalInProof_88
        exact ⟨⟨⟨h1, h2⟩, h3⟩, aevalInProof_88⟩
      · rintro ⟨hy, aevalInProof_88⟩
        exact ⟨hKInclusion_2 hy, aevalInProof_88⟩
    rw [hS]
    have hclImpl : IsClosed (K ∩ (detIdentity ∘ G + χ ∘ (detIdentity ∘ F)) ⁻¹' Set.Iic c) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun q hq => (hρ q (hKInclusion_2 hq)).continuousAt.continuousWithinAt) hK isClosed_Iic
    refine (isCompact_closedBall (0 : Space m) (c + 1)).of_isClosed_subset hclImpl fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1.1.1
    have hi : ‖y i‖ ^ 2 ≤ detIdentity y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]


theorem normIdentity_3 {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem detIdentityIdentity_30 {m : ℕ} (a : ℂ) (q : Space m) :
    detIdentity (Fin.cons a q : Space (m + 1)) = ‖a‖ ^ 2 + detIdentity q := by
  simp only [detIdentity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def B {m : ℕ} (g : Space m → ℂ) (k : ℕ) : Set (Space m) :=
  {q | g q ≠ 0 ∧ detIdentity q + ‖(g q)⁻¹‖ ^ 2 < k + 1}

theorem ofRealSqrt (hL : Hyperbolic.SpaceContDiffAtCondition) {m : ℕ} {g : Space m → ℂ} (hg : Continuous g)
    (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q) (k : ℕ) : IsOpenContDiffOnCondition (B g k) := by
  set c : ℂ := Complex.ofReal (Real.sqrt ((k : ℝ) + 1))⁻¹ with hc
  set F : Space m → Space (m + 1) := fun q => c • (Fin.cons (g q)⁻¹ q : Space (m + 1)) with hF
  have analyticAtInProof_74 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q := by
    intro q hq
    have hG : AnalyticAt ℂ (fun q => (Fin.cons (g q)⁻¹ q : Space (m + 1))) q := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact (hgA q hq).inv hq
      · simp only [Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
    exact hG.const_smul (c := c)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc2Impl : ‖c‖ ^ 2 = ((k : ℝ) + 1)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk.le]
  have hsetImpl : B g k = {q | g q ≠ 0 ∧ detIdentity (F q) < 1} := by
    ext q
    simp only [B, Set.mem_ofPred_eq, hF, normIdentity_3, detIdentityIdentity_30, hc2Impl]
    refine and_congr_right fun _ => ?_
    rw [inv_mul_lt_iff₀ hk, mul_one, add_comm (detIdentity q)]
  rw [hsetImpl]
  exact detIdentityDistinct hL hg hgA analyticAtInProof_74

theorem isCompactInclusion {m : ℕ} {g : Space m → ℂ} (hg : Continuous g) (k : ℕ) :
    IsCompact (closure (B g k)) ∧ closure (B g k) ⊆ {q | g q ≠ 0} := by
  set c : ℝ := (k : ℝ) + 1 with hc
  have hk : (0 : ℝ) < c := by positivity
  set K := {q : Space m | detIdentity q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with hLogIdentity_4
  have hK : IsClosed K :=
    (isClosed_le (contDiffGt (r := 0)).continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
  have hBK : B g k ⊆ K := by
    intro q hq
    obtain ⟨h1, h2⟩ := hq
    have hGPos : 0 < ‖g q‖ ^ 2 := by have := norm_pos_iff.mpr h1; positivity
    have hPlaceIdentity_4 : ‖(g q)⁻¹‖ ^ 2 * ‖g q‖ ^ 2 = 1 := by
      rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ hGPos.ne'
    have hValuationIdentityIdentity_3 : 0 ≤ ‖(g q)⁻¹‖ ^ 2 := by positivity
    have hq0Impl := valueNonneg_9 q
    refine ⟨by linarith, ?_⟩
    nlinarith
  have hclImpl : closure (B g k) ⊆ K := closure_minimal hBK hK
  refine ⟨(isCompact_closedBall (0 : Space m) (c + 1)).of_isClosed_subset isClosed_closure
    (hclImpl.trans fun y hy => ?_), hclImpl.trans fun q hq h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1
    have hi : ‖y i‖ ^ 2 ≤ detIdentity y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]
  · have := hq.2
    rw [h, norm_zero] at this
    norm_num at this

end continuousHyperbolic

theorem continuousHyperbolic : ArithmeticCondition_592 := by
  intro evalEqPow n Δ
  have hg : Continuous fun ξ : Hyperbolic.Space n => MvPolynomial.eval ξ Δ :=
    MvPolynomial.continuous_eval Δ
  have hgA : ∀ q : Hyperbolic.Space n, MvPolynomial.eval q Δ ≠ 0 →
      AnalyticAt ℂ (fun ξ : Hyperbolic.Space n => MvPolynomial.eval ξ Δ) q :=
    fun q _ => AnalyticOnNhd.eval_mvPolynomial Δ q (Set.mem_univ q)
  refine ⟨continuousHyperbolic.B (fun ξ => MvPolynomial.eval ξ Δ), ?_, ?_, fun k =>
    ⟨continuousHyperbolic.ofRealSqrt evalEqPow.fderivInProof hg hgA k, continuousHyperbolic.isCompactInclusion hg k⟩⟩
  · intro a b hab q hq
    refine ⟨hq.1, lt_of_lt_of_le hq.2 ?_⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.1
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_gt (Hyperbolic.detIdentity ξ + ‖(MvPolynomial.eval ξ Δ)⁻¹‖ ^ 2)
      exact ⟨k, h, by linarith [continuousHyperbolic.valueNonneg_9 ξ]⟩

end Arithmetic.MilnorWood.L2Extension
