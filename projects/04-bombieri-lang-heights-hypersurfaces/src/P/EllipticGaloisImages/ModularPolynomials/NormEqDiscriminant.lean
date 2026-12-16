module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplexEqAdd
public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity
public import P.EllipticGaloisImages.ModularPolynomials.ProdCoeSortProdEquivEq
public import P.EllipticGaloisImages.ModularPolynomials.HasSumAlgebraMapCondition
public import P.EllipticGaloisImages.ModularPolynomials.SizeBound
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Function.Periodic Metric

open scoped MatrixGroups Real Nat

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

private lemma differentiableOnEqQParam : ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 1) ∧ J 0 = 1 ∧
    ∀ τ : ℍ, qParam 1 τ * discriminantInProof_2 τ = J (qParam 1 τ) := by
  obtain ⟨c, hc0, -, hc⟩ := hasSumIdentity
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ) with hp
  have hr : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hCompletionIdentityEqUnfold : (0 : ℝ) < r := by positivity
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -Real.log r / (2 * π) := ⟨_, rfl⟩
    have hy0 : 0 < y := hy ▸ div_pos (neg_pos.2 (Real.log_neg hCompletionIdentityEqUnfold hr1)) (by positivity)
    let τ : ℍ := ⟨(y : ℂ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; exact hy0⟩
    have hq : ‖qParam 1 (τ : ℂ)‖ = r := by
      have himImpl : (τ : ℂ).im = y := by
        change ((y : ℂ) * Complex.I).im = y
        rw [Complex.mul_I_im, Complex.ofReal_re]
      rw [norm_qParam, himImpl, hy]
      have : -2 * π * (-Real.log r / (2 * π)) / 1 = Real.log r := by
        field_simp
      rw [this, Real.exp_log hCompletionIdentityEqUnfold]
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa [p, norm_mul, norm_pow, hq] using (hc τ).summable.tendsto_atTop_zero.norm
  have hsum : ∀ z, p.sum z = ∑' n, (c n : ℂ) * z ^ n := fun z ↦ by
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  refine ⟨p.sum, ?_, ?_, fun τ ↦ ?_⟩
  · have hball : ball (0 : ℂ) 1 = eball 0 1 := by
      simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := 1)).symm
    rw [hball]
    exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).differentiableOn.mono
      (eball_subset_eball hr)
  · change FormalMultilinearSeries.ofScalarsSum _ 0 = 1
    simp [hc0]
  · rw [hsum, (hc τ).tsum_eq]

private def expInProof_123 (x : ℕ × ℕ × ℕ) : ℂ :=
  Complex.exp (((2 * π * x.2.1 / x.2.2 : ℝ) : ℂ) * Complex.I)

private lemma expEqOne_25 (x : ℕ × ℕ × ℕ) : ‖expInProof_123 x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def isIntegralAdjoin_3 (m : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := max m (x.1 ^ 2)

private def valuationEqAlgebraMap (J : ℂ → ℂ) (m : ℕ) (x : ℕ × ℕ × ℕ) (t : ℂ) : ℂ :=
  t ^ (isIntegralAdjoin_3 m x - m) * J (t ^ m) -
    (expInProof_123 x)⁻¹ * t ^ (isIntegralAdjoin_3 m x - x.1 ^ 2) * J (expInProof_123 x * t ^ (x.1 ^ 2))

private lemma periodicIdentity {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    qParam 1 (τ : ℂ) = qParam m τ ^ m := by
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

private lemma qParamEqExp_3 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ divisorsAntidiagonalBiUnion m) (τ : ℍ) :
    qParam 1 (ofComplexInProof_2 x τ : ℂ) = expInProof_123 x * qParam m τ ^ (x.1 ^ 2) := by
  obtain ⟨sumBound, hm0, -⟩ := mulIff_5.1 hx
  have ha : (x.1 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← sumBound, Nat.cast_eq_zero.1 h, zero_mul])
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← sumBound, Nat.cast_eq_zero.1 h, mul_zero])
  rw [ofComplexEqAdd hx, expInProof_123, qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [← sumBound]
  push_cast
  field_simp
  ring

private lemma qParamIdentity_9 {J : ℂ → ℂ} (hJImpl : ∀ τ : ℍ, qParam 1 τ * discriminantInProof_2 τ = J (qParam 1 τ))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ divisorsAntidiagonalBiUnion m) (τ : ℍ) :
    valuationEqAlgebraMap J m x (qParam m τ) =
      qParam m τ ^ isIntegralAdjoin_3 m x * (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ)) := by
  have hw : expInProof_123 x ≠ 0 := Complex.exp_ne_zero _
  have h1 : qParam m τ ^ (isIntegralAdjoin_3 m x - m) * qParam m τ ^ m = qParam m τ ^ isIntegralAdjoin_3 m x :=
    pow_sub_mul_pow _ (le_max_left _ _)
  have h2 : qParam m τ ^ (isIntegralAdjoin_3 m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2) =
      qParam m τ ^ isIntegralAdjoin_3 m x :=
    pow_sub_mul_pow _ (le_max_right _ _)
  rw [valuationEqAlgebraMap, ← periodicIdentity hm τ, ← qParamEqExp_3 hx τ, ← hJImpl τ,
    ← hJImpl (ofComplexInProof_2 x τ), periodicIdentity hm τ, qParamEqExp_3 hx τ]
  calc _ = (qParam m τ ^ (isIntegralAdjoin_3 m x - m) * qParam m τ ^ m) * discriminantInProof_2 τ -
        ((expInProof_123 x)⁻¹ * expInProof_123 x) *
          (qParam m τ ^ (isIntegralAdjoin_3 m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2)) *
            discriminantInProof_2 (ofComplexInProof_2 x τ) := by ring
    _ = _ := by rw [h1, h2, inv_mul_cancel₀ hw]; ring

private lemma differentiableOnBall_2 {J : ℂ → ℂ} (hJImpl : DifferentiableOn ℂ J (ball 0 1))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ divisorsAntidiagonalBiUnion m) :
    DifferentiableOn ℂ (valuationEqAlgebraMap J m x) (ball 0 1) := by
  obtain ⟨sumBound, hm0, -⟩ := mulIff_5.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← sumBound, h, zero_mul])
  have h1 : Set.MapsTo (fun t : ℂ ↦ t ^ m) (ball 0 1) (ball 0 1) := fun t ht ↦ by
    simp only [mem_ball, dist_zero_right, norm_pow] at ht ⊢
    exact pow_lt_one₀ (norm_nonneg _) ht hm.ne'
  have h2 : Set.MapsTo (fun t : ℂ ↦ expInProof_123 x * t ^ (x.1 ^ 2)) (ball 0 1) (ball 0 1) :=
    fun t ht ↦ by
      simp only [mem_ball, dist_zero_right, norm_mul, norm_pow, expEqOne_25, one_mul] at ht ⊢
      exact pow_lt_one₀ (norm_nonneg _) ht ha
  have hp : ∀ n : ℕ, DifferentiableOn ℂ (fun t : ℂ ↦ t ^ n) (ball 0 1) := fun n ↦
    (differentiable_pow n).differentiableOn
  exact ((hp _).mul (hJImpl.comp (hp m) h1)).sub
    (((differentiableOn_const _).mul (hp _)).mul
      (hJImpl.comp ((differentiableOn_const _).mul (hp _)) h2))

private lemma normEqOne_30 {J : ℂ → ℂ} (hJ0Impl : J 0 = 1) {m : ℕ} (hsq : ¬IsSquare m)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ divisorsAntidiagonalBiUnion m) : ‖valuationEqAlgebraMap J m x 0‖ = 1 := by
  obtain ⟨sumBound, hm0, -⟩ := mulIff_5.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← sumBound, h, zero_mul])
  have hNeInProof : x.1 ^ 2 ≠ m := fun h ↦ hsq ⟨x.1, by rw [← h, sq]⟩
  rcases lt_or_gt_of_ne hNeInProof with h | h
  · have he : isIntegralAdjoin_3 m x = m := max_eq_left h.le
    simp [valuationEqAlgebraMap, he, hJ0Impl, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0]
  · have he : isIntegralAdjoin_3 m x = x.1 ^ 2 := max_eq_right h.le
    simp [valuationEqAlgebraMap, he, hJ0Impl, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0,
      expEqOne_25]

private lemma mDvdSum (m : ℕ) : m ∣ ∑ x ∈ divisorsAntidiagonalBiUnion m, isIntegralAdjoin_3 m x := by
  have hdisj : (m.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      fun ad ↦ (Finset.range ad.2).image fun b ↦ (ad.1, b, ad.2) := by
    intro ad _ addLtR _ hNeInProof
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', -, h⟩ := Finset.mem_image.1 hx'
    simp only [Prod.mk.injEq] at h
    exact hNeInProof (Prod.ext h.1 h.2.2).symm
  rw [divisorsAntidiagonalBiUnion, Finset.sum_biUnion hdisj]
  refine Finset.dvd_sum fun ad sumBound ↦ ?_
  rw [Finset.sum_image fun b _ c _ h ↦ by simpa using h]
  simp only [isIntegralAdjoin_3, Finset.sum_const, Finset.card_range, smul_eq_mul]
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 sumBound
  rcases le_total m (ad.1 ^ 2) with h | h
  · rw [max_eq_right h]
    exact ⟨ad.1, by rw [← hmul]; ring⟩
  · rw [max_eq_left h]
    exact dvd_mul_left _ _

theorem normEqDiscriminant {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    ∃ a : ℕ, ∃ c : ℕ → ℂ, ‖c 0‖ = 1 ∧ HasSumAlgebraMapCondition 1 a c
      fun τ ↦ ∏ x ∈ divisorsAntidiagonalBiUnion m, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ)) := by
  obtain ⟨J, hJdImpl, hJ0Impl, hJImpl⟩ := differentiableOnEqQParam
  have : NeZero m := ⟨hm.ne'⟩
  set f : ℍ → ℂ := fun τ ↦ ∏ x ∈ divisorsAntidiagonalBiUnion m, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ))
    with hf
  let G : ℂ → ℂ := fun t ↦ ∏ x ∈ divisorsAntidiagonalBiUnion m, valuationEqAlgebraMap J m x t
  let E := ∑ x ∈ divisorsAntidiagonalBiUnion m, isIntegralAdjoin_3 m x
  have differentiableAtInProof_33 : DifferentiableOn ℂ G (ball 0 1) :=
    DifferentiableOn.fun_finsetProd fun x hx ↦ differentiableOnBall_2 hJdImpl hm hx
  have hGf : ∀ τ : ℍ, G (qParam m τ) = qParam m τ ^ E * f τ := by
    intro τ
    simp only [G, f, E, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx ↦ qParamIdentity_9 hJImpl hm hx τ
  let e : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  have hexpImpl : HasSumAlgebraMapCondition m E e f := by
    intro τ
    have hT : qParam m τ ∈ ball (0 : ℂ) 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one m τ
    rw [← hGf]
    convert Complex.hasSum_taylorSeries_on_ball differentiableAtInProof_33 hT using 1
    ext n
    simp only [e, sub_zero, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hper : ∀ τ, f (ModularGroup.T • τ) = f τ := by
    have h : ∀ σ, f σ = (discriminantInProof_3 m σ).eval (discriminantInProof_2 σ) := fun σ ↦ by
      simp [f, discriminantInProof_3, Polynomial.eval_prod]
    intro τ
    rw [h, h, prodCoeSortProdEquivEq, discriminantIdentity]
  have hE : E % m = 0 := Nat.mod_eq_zero_of_dvd (mDvdSum m)
  refine ⟨E / m, fun n ↦ e (m * n + E % m), ?_, hexpImpl.sizeBound hm hper⟩
  simp only [hE, mul_zero, add_zero, e, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, G, norm_prod]
  exact Finset.prod_eq_one fun x hx ↦ normEqOne_30 hJ0Impl hsq hx

end UpperHalfPlaneMatrixGroupsTheory_2
