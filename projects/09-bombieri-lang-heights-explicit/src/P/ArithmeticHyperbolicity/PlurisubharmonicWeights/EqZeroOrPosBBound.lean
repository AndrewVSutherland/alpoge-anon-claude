import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.FderivNonpos

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff
open Arithmetic.Hyperbolic.ArithmeticHyperbolicCondition_19.ContDiffAtIsLocalMinOfDerivDerivTheory

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

private lemma ExpCondition.bBound_10 {Ω K : Set (Space n)} {w : Space n → ℝ} (hw : ExpCondition Ω w)
    (hK : IsCompact K) (hKInclusion_2 : K ⊆ Ω) : ∃ b, ∀ z ∈ K, |w z| ≤ b := by
  obtain ⟨B, hB⟩ := (hw.1.mono hKInclusion_2).bddAbove_of_isCompact hK
  choose! β hβ using hw.2
  obtain ⟨t, htKImpl, hcover⟩ := hK.elim_nhds_subcover (fun y => {z | β y ≤ w z})
    (fun y hy => hβ y (hKInclusion_2 hy))
  refine ⟨max B (∑ y ∈ t, |β y|), fun z hz => abs_le.2 ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcover hz)
    have h1 : |β y| ≤ ∑ y ∈ t, |β y| := Finset.single_le_sum (fun y _ => abs_nonneg (β y)) hy
    have h2 : -|β y| ≤ β y := neg_abs_le _
    have h3 : β y ≤ w z := hzy
    linarith [le_max_right B (∑ y ∈ t, |β y|)]
  · exact (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)

private lemma ExpCondition.measurableIndicator {Ω K : Set (Space n)} {w : Space n → ℝ} (hw : ExpCondition Ω w)
    (hK : IsClosed K) (hKInclusion_2 : K ⊆ Ω) : Measurable (K.indicator w) := by
  refine measurable_of_Iio fun a => ?_
  obtain ⟨u, hu, hua⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 (hw.1.mono hKInclusion_2) a
  have : K.indicator w ⁻¹' Iio a = (K ∩ u) ∪ (Kᶜ ∩ {_x | 0 < a}) := by
    ext x
    by_cases hx : x ∈ K
    · have := congrArg (x ∈ ·) hua
      simp only [mem_inter_iff, mem_preimage, mem_Iio, hx, true_and, eq_iff_iff] at this
      simp [hx, this]
    · simp [hx]
  rw [this]
  exact (hK.measurableSet.inter hu.measurableSet).union
    (hK.measurableSet.compl.inter (MeasurableSet.const _))

private lemma contDiffInProof_11 {ρ W : Space n → ℝ} {s b : ℝ} (hρ : ContDiffTsupportCondition ρ) (hs : 0 < s)
    (hW : Measurable W) (hb : ∀ z, |W z| ≤ b) : ContDiff ℝ 3 (arithmeticHyperbolic ρ s W) := by
  set g : Space n → ℝ := fun t => (s ^ Module.finrank ℝ (Space n))⁻¹ * ρ ((-s⁻¹) • t) with hg
  have continuousInProof_99 : HasCompactSupport ρ :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have hgcImpl : HasCompactSupport g :=
    (continuousInProof_99.comp_smul (neg_ne_zero.2 (inv_ne_zero hs.ne'))).mul_left
  have hgd : ContDiff ℝ 3 g :=
    contDiff_const.mul ((hρ.1.of_le (by simp)).comp (contDiff_const_smul _))
  have hWl : LocallyIntegrable W volume :=
    (locallyIntegrable_const b).mono hW.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using (hb x).trans (le_abs_self b))
  have hconv : arithmeticHyperbolic ρ s W = convolution g W (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hg, mul_assoc]
    rw [integral_const_mul]
    have h1 := Measure.integral_comp_smul (μ := (volume : Measure (Space n)))
      (fun t => ρ ((-s⁻¹) • t) * W (x - t)) s
    have h2 : ∀ u : Space n, (-s⁻¹) • s • u = -u := fun u => by
      rw [smul_smul, neg_mul, inv_mul_cancel₀ hs.ne', neg_one_smul]
    simp only [h2] at h1
    have h3 := integral_neg_eq_self (fun u : Space n => ρ u * W (x + s • u)) (volume : Measure (Space n))
    simp only [smul_neg, ← sub_eq_add_neg] at h3
    rw [arithmeticHyperbolic, ← h3, h1, smul_eq_mul, abs_of_pos (by positivity)]
  rw [hconv]
  exact_mod_cast hgcImpl.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (n := 3) hgd hWl


private lemma ballBound_11 {d : ℕ} {ρ W : Space n → ℝ} {s b c₀ : ℝ} (hρ : ContDiffTsupportCondition ρ)
    (hW : Measurable W) (hb : ∀ z, |W z| ≤ b) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] Space n) (y : Space n)
    (h : ∀ ζ ∈ tsupport ρ, W (y + s • ζ) ≤
      ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2)) :
    arithmeticHyperbolic ρ s W y ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (arithmeticHyperbolic ρ s W (y + L x) - c₀ * ‖x‖ ^ 2) := by
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) 1
  set ν := volume.restrict B
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have integrableInProof_22 : Integrable ρ := hρ.1.continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall))
  have hq : Integrable (fun x : EuclideanSpace ℝ (Fin d) => c₀ * ‖x‖ ^ 2) ν :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => c₀ * ‖x‖ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hsizeInProof_2 : ∀ z, ‖W z‖ ≤ b := fun z => by simpa [Real.norm_eq_abs] using hb z
  have hH : Integrable (fun p : Space n × EuclideanSpace ℝ (Fin d) => W (y + s • p.1 + L p.2) * (ρ p.1 * 1))
      (volume.prod ν) :=
    (integrableInProof_22.mul_prod (integrable_const (1 : ℝ))).bdd_mul
      (hW.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => hsizeInProof_2 _)
  have hK : Integrable (fun p : Space n × EuclideanSpace ℝ (Fin d) => ρ p.1 * (c₀ * ‖p.2‖ ^ 2))
      (volume.prod ν) := integrableInProof_22.mul_prod hq
  set F : Space n → EuclideanSpace ℝ (Fin d) → ℝ := fun ζ x => ρ ζ * (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2)
  have hF : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine (hH.sub hK).congr (Eventually.of_forall fun p => ?_)
    simp only [F, Function.uncurry, mul_one, Pi.sub_apply]; ring
  have hinner : ∀ x, ∫ ζ, F ζ x = arithmeticHyperbolic ρ s W (y + L x) - c₀ * ‖x‖ ^ 2 := by
    intro x
    have h1 : Integrable (fun ζ => ρ ζ * W (y + L x + s • ζ)) := by
      simpa [mul_comm] using integrableInProof_22.bdd_mul (hW.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ζ => hsizeInProof_2 (y + L x + s • ζ))
    simp only [F, mul_sub]
    rw [integral_sub (by simpa only [add_right_comm] using h1) (integrableInProof_22.mul_const _), integral_mul_const,
      hρ.2.2.2.1, one_mul, arithmeticHyperbolic]
    simp only [add_right_comm]
  have hV : ∀ ζ, ρ ζ * ⨍ x in B, (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2) =
      (volume.real B)⁻¹ * ∫ x, F ζ x ∂ν := by
    intro ζ
    rw [setAverage_eq, smul_eq_mul, integral_const_mul]; ring
  calc arithmeticHyperbolic ρ s W y = ∫ ζ, ρ ζ * W (y + s • ζ) := rfl
    _ ≤ ∫ ζ, (volume.real B)⁻¹ * ∫ x, F ζ x ∂ν := by
        refine integral_mono ?_ (hF.integral_prod_left.const_mul _) fun ζ => ?_
        · simpa [mul_comm] using integrableInProof_22.bdd_mul (hW.comp (by fun_prop)).aestronglyMeasurable
            (Eventually.of_forall fun ζ => hsizeInProof_2 (y + s • ζ))
        · rw [← hV]
          by_cases hζ : ζ ∈ tsupport ρ
          · exact mul_le_mul_of_nonneg_left (h ζ hζ) (hρ.2.1 ζ)
          · simp [image_eq_zero_of_notMem_tsupport hζ]
    _ = ⨍ x in B, (arithmeticHyperbolic ρ s W (y + L x) - c₀ * ‖x‖ ^ 2) := by
        rw [integral_const_mul, integral_integral_swap hF, setAverage_eq, smul_eq_mul]
        simp only [hinner]; rfl

private lemma ballPos_2 {d : ℕ} (hd : 0 < d) :
    0 < ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h => by simpa using congrArg (fun v => v ⟨0, hd⟩) h⟩⟩
  have hB0 : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measure_ball_pos _ _ one_pos
  rw [setAverage_eq, smul_eq_mul]
  refine mul_pos (inv_pos.mpr (ENNReal.toReal_pos hB0.ne' measure_ball_lt_top.ne)) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)]
  refine hB0.trans_le (le_of_eq ?_)
  have : Function.support (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) ∩ ball 0 1 = ball 0 1 \ {0} := by
    ext x; simp [and_comm]
  rw [this, measure_sdiff_null (measure_singleton 0)]


private def spaceInProof_17 (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin 2) : Space n :=
  ![(1 : ℂ), I] p.2 • M p.1

private def euclideanSpaceSpace (M : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℝ (Fin (n * 2)) →L[ℝ] Space n :=
  ∑ k, (EuclideanSpace.proj k).smulRight (spaceInProof_17 M (finProdFinEquiv.symm k))

private lemma euclideanSpaceEqSpace (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin (n * 2)) :
    euclideanSpaceSpace M (EuclideanSpace.single k 1) = spaceInProof_17 M (finProdFinEquiv.symm k) := by
  simp [euclideanSpaceSpace]

private lemma fderivIdentity_130 (M : Matrix (Fin n) (Fin n) ℂ) (f : Space n → ℝ) (z : Space n) :
    ∑ k, fderiv ℝ (fderiv ℝ f) z (euclideanSpaceSpace M (EuclideanSpace.single k 1)) (euclideanSpaceSpace M (EuclideanSpace.single k 1)) =
      4 * ∑ j, fderivInProof f z (M j) := by
  simp only [euclideanSpaceEqSpace]
  rw [finProdFinEquiv.symm.sum_comp (fun p => fderiv ℝ (fderiv ℝ f) z (spaceInProof_17 M p) (spaceInProof_17 M p)),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two, spaceInProof_17, fderivInProof]
  ring

private lemma matrixIdentity_1349 (M : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin (n * 2))) :
    euclideanSpaceSpace M x = Matrix.vecMul (fun j => (x (finProdFinEquiv (j, 0)) : ℂ) + x (finProdFinEquiv (j, 1)) * I) M := by
  simp only [euclideanSpaceSpace, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [← finProdFinEquiv.sum_comp]
  ext i
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, spaceInProof_17, Matrix.vecMul, dotProduct, Finset.sum_apply,
    Complex.real_smul, add_mul, Finset.sum_add_distrib, mul_assoc, mul_comm I]

private lemma zIdentity_68 (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    ∃ P : Space n →L[ℝ] EuclideanSpace ℝ (Fin (n * 2)), (∀ x, P (euclideanSpaceSpace M x) = x) ∧ ∀ z, euclideanSpaceSpace M (P z) = z := by
  have hinj : Function.Injective (euclideanSpaceSpace M : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] Space n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hvImpl := congrArg (fun v => Matrix.vecMul v M⁻¹) ((matrixIdentity_1349 M x).symm.trans hx)
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.vecMul_one,
      Matrix.zero_vecMul] at hvImpl
    ext k
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    have h := congrFun hvImpl j
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    fin_cases i <;> simpa
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n * 2))) = Module.finrank ℝ (Space n) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hbij : Function.Bijective (euclideanSpaceSpace M : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] Space n) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let e := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  exact ⟨e.symm, fun x => e.symm_apply_apply x, fun z => e.apply_symm_apply z⟩


private lemma ballBound_9 (padicNormInProof : EuclideanSpaceUpperSemicontinuous) {Ω : Set (Space n)} {w : Space n → ℝ} {c : ℝ}
    (hw : ExpCondition Ω w) (hAevalNeZero_3 : SpaceContDiffCondition_2 Ω c w) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : 1 < c * ‖M.det‖ ^ 2) (z : Space n) {r : ℝ} (hr : 0 < r)
    (hz : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, z + r • euclideanSpaceSpace M x ∈ Ω) :
    w z ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1,
      (w (z + r • euclideanSpaceSpace M x) - r ^ 2 * ‖x‖ ^ 2) := by
  have hdetImpl : M.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hM
    norm_num at hM
  obtain ⟨P, hPL, hLP⟩ := zIdentity_68 M hdetImpl
  have hA : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => z + r • euclideanSpaceSpace M x := by fun_prop
  obtain ⟨b, hb⟩ := hw.bBound_10 ((isCompact_closedBall 0 1).image hA)
    (by rintro _ ⟨x, hx, rfl⟩; exact hz x hx)
  have key := padicNormInProof (n * 2) (fun x => w (z + r • euclideanSpaceSpace M x) - r ^ 2 * ‖x‖ ^ 2) (-b - r ^ 2) ?_ ?_ ?_
  · simpa using key
  · have h1 : UpperSemicontinuousOn (fun x => w (z + r • euclideanSpaceSpace M x)) (closedBall 0 1) :=
      hw.1.comp hA.continuousOn (fun x hx => hz x hx)
    have h2 : UpperSemicontinuousOn (fun x : EuclideanSpace ℝ (Fin (n * 2)) => -(r ^ 2 * ‖x‖ ^ 2))
        (closedBall 0 1) := (by fun_prop : Continuous _).continuousOn.upperSemicontinuousOn
    simpa [sub_eq_add_neg] using h1.add h2
  · intro x hx
    have h1 := abs_le.mp (hb _ ⟨x, hx, rfl⟩)
    have h2 : ‖x‖ ≤ 1 := by simpa using hx
    have h3 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg r]
  · intro x₀ hx₀ ψ hψ hmax
    set K : Space n →L[ℝ] EuclideanSpace ℝ (Fin (n * 2)) := r⁻¹ • P with hK
    set a : EuclideanSpace ℝ (Fin (n * 2)) := -K z with ha
    have hback : ∀ x, a + K (z + r • euclideanSpaceSpace M x) = x := by
      intro x
      simp [a, K, map_add, map_smul, hPL, smul_smul, hr.ne']
    have hMatrix_5 : ∀ z', z + r • euclideanSpaceSpace M (a + K z') = z' := by
      intro z'
      simp [a, K, map_add, map_neg, map_smul, hLP, smul_smul, hr.ne']
    have hχ : ContDiff ℝ ∞ fun x => ψ x + r ^ 2 * ‖x‖ ^ 2 :=
      hψ.add (contDiff_const.mul (contDiff_norm_sq ℝ))
    have hΨ : ContDiff ℝ ∞ fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2 :=
      hχ.comp (contDiff_const.add K.contDiff)
    have hloc : IsLocalMax (w - fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2) (z + r • euclideanSpaceSpace M x₀) := by
      have hg : ContinuousAt (fun z' => a + K z') (z + r • euclideanSpaceSpace M x₀) := by fun_prop
      have hmax' : IsLocalMax ((fun x => w (z + r • euclideanSpaceSpace M x) - r ^ 2 * ‖x‖ ^ 2) - ψ)
          (a + K (z + r • euclideanSpaceSpace M x₀)) := by
        rw [hback]; exact hmax
      have h := IsLocalMax.comp_continuous (g := fun z' => a + K z') hmax' hg
      have heq : (w - fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2) =
          ((fun x => w (z + r • euclideanSpaceSpace M x) - r ^ 2 * ‖x‖ ^ 2) - ψ) ∘ (fun z' => a + K z') := by
        funext z'
        simp only [Pi.sub_apply, Function.comp_apply, hMatrix_5]
        ring
      rw [heq]
      exact h
    have hBallSubsetClosedBallIdentity := hAevalNeZero_3 _ (hz x₀ (ball_subset_closedBall hx₀)) _ hΨ hloc M hM
    have hsum := fderivIdentity_130 M (fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2)
      (z + r • euclideanSpaceSpace M x₀)
    have htermImpl : ∀ k, fderiv ℝ (fderiv ℝ fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2)
        (z + r • euclideanSpaceSpace M x₀) (euclideanSpaceSpace M (EuclideanSpace.single k 1)) (euclideanSpaceSpace M (EuclideanSpace.single k 1)) =
        r⁻¹ * r⁻¹ * (fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) +
          2 * r ^ 2) := by
      intro k
      have h1 := fderivIdentity_41 (χ := fun x => ψ x + r ^ 2 * ‖x‖ ^ 2) a K
        (x := z + r • euclideanSpaceSpace M x₀) (by rw [hback]; exact hχ.contDiffAt.of_le (by norm_num))
        (euclideanSpaceSpace M (EuclideanSpace.single k 1)) (euclideanSpaceSpace M (EuclideanSpace.single k 1))
      have hKL : K (euclideanSpaceSpace M (EuclideanSpace.single k 1)) = r⁻¹ • EuclideanSpace.single k 1 := by
        simp [K, hPL]
      rw [hback, hKL] at h1
      rw [h1]
      have h2 := fderivIdentity_27 (f := ψ) (g := fun x => r ^ 2 * ‖x‖ ^ 2) (x := x₀)
        (hψ.contDiffAt.of_le (by norm_num))
        ((contDiff_const.mul (contDiff_norm_sq ℝ) :
          ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (n * 2)) => r ^ 2 * ‖x‖ ^ 2).contDiffAt.of_le (by norm_num))
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
      simp only [map_smul, smul_apply, smul_eq_mul] at h2 ⊢
      rw [h2, fderivEqNorm]
      simp
      ring
    simp_rw [htermImpl, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hS : 4 * (n : ℝ) ≤ r⁻¹ * r⁻¹ * (∑ k, fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1)) + 4 * n := by
      have : r⁻¹ * r⁻¹ * ((∑ k : Fin (n * 2), fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1)) + ∑ _k : Fin (n * 2), 2 * r ^ 2) = r⁻¹ * r⁻¹ * (∑ k,
          fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) + 4 * n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
      linarith
    have h0 : 0 ≤ r⁻¹ * r⁻¹ * ∑ k, fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) := by linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h0

theorem eqZeroOrPosBBound : ArithmeticHyperbolicCondition_19 := by
  intro _ padicNormInProof n Ω w ρ c _ hw hAevalNeZero_3 hρ s hs y hysImpl M hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨b, hb⟩ := hw.bBound_10 (isCompact_closedBall y s) hysImpl
  set W := (closedBall y s).indicator w with hWdef
  have maximalIdealValuation_2 : Measurable W := hw.measurableIndicator isClosed_closedBall hysImpl
  have hb0Impl : 0 ≤ b := (abs_nonneg _).trans (hb y (mem_closedBall_self hs.le))
  have hsizeInProof_2 : ∀ z, |W z| ≤ b := by
    intro z
    by_cases hz : z ∈ closedBall y s
    · simpa [W, hz] using hb z hz
    · simpa [W, hz] using hb0Impl
  obtain ⟨a₀, ha₁, hExistsLtSubsetBallIsClosedTsupport⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set a := max a₀ 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have ha1Impl : a < 1 := max_lt ha₁ one_pos
  have hTsupportEqBallSubsetBall : tsupport ρ ⊆ ball 0 a := hExistsLtSubsetBallIsClosedTsupport.trans (ball_subset_ball (le_max_left _ _))
  have hsa : 0 < s * (1 - a) := by nlinarith
  set G := arithmeticHyperbolic ρ s W with hGdef
  have hG : ContDiff ℝ 3 G := contDiffInProof_11 hρ hs maximalIdealValuation_2 hsizeInProof_2
  have valuationAlgebraMap_5 : ∀ y', dist y' y < s * (1 - a) → ∀ ζ ∈ tsupport ρ, y' + s • ζ ∈ ball y s := by
    intro y' hy' ζ hζ
    have hQQ : ‖ζ‖ < a := by simpa using hTsupportEqBallSubsetBall hζ
    rw [mem_ball, dist_eq_norm]
    calc ‖y' + s • ζ - y‖ ≤ ‖y' - y‖ + ‖s • ζ‖ := by rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ‖y' - y‖ + s * a := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]; gcongr
      _ < s * (1 - a) + s * a := by rw [← dist_eq_norm]; linarith
      _ = s := by ring
  have logHeightLeFinrank : arithmeticHyperbolic ρ s w =ᶠ[𝓝 y] G := by
    filter_upwards [ball_mem_nhds y hsa] with y' hy'
    simp only [G, arithmeticHyperbolic]
    congr 1
    funext ζ
    by_cases hζ : ζ ∈ tsupport ρ
    · simp [W, indicator_of_mem (ball_subset_closedBall (valuationAlgebraMap_5 y' hy' ζ hζ))]
    · simp [image_eq_zero_of_notMem_tsupport hζ]
  have hBallMembership_4 : ∀ v, fderivInProof (arithmeticHyperbolic ρ s w) y v = fderivInProof G y v := by
    intro v
    simp only [fderivInProof, logHeightLeFinrank.fderiv.fderiv_eq]
  simp only [hBallMembership_4]
  by_contra hlt
  push Not at hlt
  set L := euclideanSpaceSpace M with hL
  have hD : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    (hG.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
  set Φ : EuclideanSpace ℝ (Fin (n * 2)) → ℝ := fun x => ∑ k, fderiv ℝ (fderiv ℝ G) (y + L x)
    (L (EuclideanSpace.single k 1)) (L (EuclideanSpace.single k 1)) with hΦ
  have mvPowerSeriesConstantCoeff_4 : Φ 0 = 4 * ∑ j, fderivInProof G y (M j) := by
    simp [Φ, L, fderivIdentity_130]
  have coeffInProof_58 : Continuous Φ := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((hD.comp (continuous_const.add L.continuous)).clm_apply continuous_const).clm_apply
      continuous_const
  set β : ℝ := (Φ 0 + 4 * n) / (8 * n) with hβ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hAddBound_15 : β < 1 := by
    rw [hβ, div_lt_one (by positivity)]; linarith
  have hMulEqBy_195 : Φ 0 < 4 * n * β := by
    rw [hβ]; field_simp; linarith
  obtain ⟨δ, hδ, hNatDegreeIdentity_25⟩ : ∃ δ > 0, ∀ x, dist x 0 < δ → Φ x < 4 * n * β :=
    Metric.eventually_nhds_iff.mp (coeffInProof_58.continuousAt.eventually (gt_mem_nhds hMulEqBy_195))
  set r := min (δ / 2) (s * (1 - a) / (2 * (‖L‖ + 1))) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hAevalDistinct : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, ‖r • L x‖ < s * (1 - a) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    have h1 : ‖L x‖ ≤ ‖L‖ := by simpa using L.le_opNorm_of_le hx1
    have h2 : r ≤ s * (1 - a) / (2 * (‖L‖ + 1)) := min_le_right _ _
    have h3 : r * (2 * (‖L‖ + 1)) ≤ s * (1 - a) := by
      rwa [le_div_iff₀ (by positivity)] at h2
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg (L x), norm_nonneg L]
  have hstep1 : ∀ ζ ∈ tsupport ρ, W (y + s • ζ) ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1,
      (W (y + s • ζ + (r • L) x) - r ^ 2 * ‖x‖ ^ 2) := by
    intro ζ hζ
    have hinImpl : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, y + s • ζ + r • L x ∈ ball y s := by
      intro x hx
      have := valuationAlgebraMap_5 (y + r • L x) (by simpa [dist_eq_norm] using hAevalDistinct x hx) ζ hζ
      simpa [add_right_comm] using this
    have h1 := ballBound_9 padicNormInProof hw hAevalNeZero_3 M hM (y + s • ζ) hr0
      (fun x hx => hysImpl (ball_subset_closedBall (hinImpl x hx)))
    have hW1Impl : W (y + s • ζ) = w (y + s • ζ) :=
      indicator_of_mem (ball_subset_closedBall (by simpa using hinImpl 0 (by simp))) w
    rw [hW1Impl]
    refine h1.trans (le_of_eq ?_)
    refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun x hx => ?_)
    simp only [smul_apply]
    congr 1
    exact (indicator_of_mem (ball_subset_closedBall (hinImpl x (ball_subset_closedBall hx))) w).symm
  have hstep2 := ballBound_11 hρ maximalIdealValuation_2 hsizeInProof_2 (r • L) y hstep1
  have hContinuousIdentity_10 : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => G (y + (r • L) x) :=
    hG.continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1).exists_bound_of_continuousOn
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2).sub
      hContinuousIdentity_10).continuousOn
  have hstep3 := padicNormInProof (n * 2) (fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) (-C) ?_ ?_ ?_
  rotate_left
  · exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2).sub
      hContinuousIdentity_10).continuousOn.upperSemicontinuousOn
  · intro x hx
    have := hC x hx
    simp only [Pi.sub_apply, Real.norm_eq_abs] at this
    beta_reduce
    linarith [neg_abs_le (β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x))]
  · intro x₀ hx₀ ψ hψ hmax
    have encodeInProof_10 : ContDiffAt ℝ 2 (fun x => G (y + (r • L) x)) x₀ :=
      (hG.comp (contDiff_const.add (r • L).contDiff)).contDiffAt.of_le (by norm_num)
    have hQ : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2) x₀ :=
      ((contDiff_const.mul (contDiff_norm_sq ℝ) :
        ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2)).contDiffAt.of_le
        (by norm_num)
    have hu : ContDiffAt ℝ 2 (fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀ := hQ.sub encodeInProof_10
    have hContDiffAtIdentity_2 : ContDiffAt ℝ 2 ψ x₀ := hψ.contDiffAt.of_le (by norm_num)
    have htermImpl : ∀ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) ≤
        fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
      intro k
      have h1 := fderivNonpos (hu.sub hContDiffAtIdentity_2) hmax (EuclideanSpace.single k 1)
      have h2 := fderivIdentity_19 (f := fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) (g := ψ)
        hu hContDiffAtIdentity_2 (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
      rw [h2] at h1
      linarith
    have hvalImpl : ∀ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
        2 * β * r ^ 2 - r * r * fderiv ℝ (fderiv ℝ G) (y + L (r • x₀)) (L (EuclideanSpace.single k 1))
          (L (EuclideanSpace.single k 1)) := by
      intro k
      rw [fderivIdentity_19 hQ encodeInProof_10, fderivEqNorm,
        fderivIdentity_41 (χ := G) y (r • L) (hG.contDiffAt.of_le (by norm_num))]
      simp [map_smul]
      ring
    have finsuppSingle_53 : Φ (r • x₀) < 4 * n * β := by
      apply hNatDegreeIdentity_25
      have hx1 : ‖x₀‖ < 1 := by simpa using hx₀
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
      have : r ≤ δ / 2 := min_le_left _ _
      nlinarith [norm_nonneg x₀]
    have hsum : ∑ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = 4 * n * β * r ^ 2 - r * r * Φ (r • x₀) := by
      simp only [hvalImpl, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Φ]
      push_cast
      ring
    have hpos : 0 ≤ ∑ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
      rw [hsum]
      nlinarith [mul_pos hr0 hr0]
    exact hpos.trans (Finset.sum_le_sum fun k _ => htermImpl k)
  have hint : ∀ f : EuclideanSpace ℝ (Fin (n * 2)) → ℝ, Continuous f →
      IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1) :=
    fun f hf => (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hsq : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => ‖x‖ ^ 2 := by fun_prop
  have hm := ballPos_2 (d := n * 2) (by omega)
  simp only [setAverage_eq, smul_eq_mul] at hstep2 hstep3 hm
  rw [integral_sub (hint _ hContinuousIdentity_10) ((hint _ hsq).const_mul _), integral_const_mul] at hstep2
  rw [integral_sub ((hint _ hsq).const_mul _) (hint _ hContinuousIdentity_10), integral_const_mul] at hstep3
  simp only [map_zero, add_zero, norm_zero] at hstep3
  have hpos := mul_pos (mul_pos hr0 hr0) hm
  nlinarith

end Arithmetic.Hyperbolic
