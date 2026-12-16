module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd2

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.YxHyxTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

private theorem mulBoundInProof_60 {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 5)
    (hK : 1 ≤ K * t ^ 4) (hΛ : t ^ 20 ≤ Λ) : H / (K * Λ) ≤ 1 / 10 := by
  have ht0Impl : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK0 : 0 < K := by
    by_contra hk
    push_neg at hk
    have : K * t ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (pow_nonneg ht0Impl.le 4)
    linarith
  have expInProof_148 : t ^ 16 ≤ K * Λ := by
    calc t ^ 16 = 1 * t ^ 16 := by ring
      _ ≤ (K * t ^ 4) * t ^ 16 := mul_le_mul_of_nonneg_right hK (pow_nonneg ht0Impl.le 16)
      _ = K * t ^ 20 := by ring
      _ ≤ K * Λ := mul_le_mul_of_nonneg_left hΛ hK0.le
  have h11Impl : (10 : ℝ) ^ 17 ≤ t ^ 11 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 11)
  have complexInProof_9 : c * t ^ 5 ≤ 10 ^ 16 * t ^ 5 := mul_le_mul_of_nonneg_right hc (pow_nonneg ht0Impl.le 5)
  have hMulEqLtOfLtOfLe : 0 < K * Λ := lt_of_lt_of_le (pow_pos ht0Impl 16) expInProof_148
  rw [div_le_iff₀ hMulEqLtOfLtOfLe]
  have : 10 ^ 16 * t ^ 5 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 5 * 10 = 10 ^ 17 * t ^ 5 := by ring
      _ ≤ t ^ 11 * t ^ 5 := mul_le_mul_of_nonneg_right h11Impl (pow_nonneg ht0Impl.le 5)
      _ = t ^ 16 := by ring
  nlinarith

private theorem dLeAdd_4 {d a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (h : d ^ 2 ≤ a ^ 2 + δ ^ 2) :
    d ≤ a + δ := by
  by_contra hc
  push_neg at hc
  have h0 : 0 ≤ a + δ := by linarith
  have : (a + δ) ^ 2 < d ^ 2 := by nlinarith
  nlinarith [mul_nonneg ha hδ]

theorem distGt_9 (sc : ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData) (hω : w.subalgebraInProof sc.ω) (hc : w.algebraMapInProof ≤ sc.T) {x x' f f' : w.W.M.F}
    {subalgebraEnd_3 FInProof efImpl : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x sc.G sc.G sc.e) (hx' : w.IsHomogeneousSubalgebraCondition x' sc.G sc.G sc.e) (rEqZero : f.firstMoment = 0)
    (hValueEqZero_26 : f'.firstMoment = 0) (hf : w.IsHomogeneousSubalgebraCondition f subalgebraEnd_3 FInProof efImpl) (hf' : w.IsHomogeneousSubalgebraCondition f' subalgebraEnd_3 FInProof efImpl) (hOneLeSubalgebraEnd : 1 ≤ subalgebraEnd_3)
    (hSubalgebraEndMembership : subalgebraEnd_3 ≤ 10 * (sc.G / sc.e)) (hValueNonneg_83 : 0 ≤ FInProof) (hBf : FInProof ≤ 3000 * w.algebraMapInProof * sc.G) :
    sc.ω.EvalGtNcardCondition (3 / 10) fun P =>
      dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P f) ≤ 3 * sc.e + 2 * efImpl ∧
      dist (w.polynomialIdentity P (x' ⊞₂ f')) (w.polynomialIdentity P x' ⊞₂ w.polynomialIdentity P f') ≤ 3 * sc.e + 2 * efImpl ∧
      dist (x ⊞₂ f) (x' ⊞₂ f') ≤ dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P (x' ⊞₂ f')) + 5 * sc.e + 4 * efImpl := by
  have he : 0 < sc.e := sc.valuePos
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hEBound : sc.e ≤ 1 / sc.T := sc.addLeLog
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans hEBound (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT hIndepGt
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.hPowBound
  obtain ⟨t, adicAbvAddLeMax_2⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← adicAbvAddLeMax_2] at hΛ
  have hHfIdentity : subalgebraEnd_3 ≤ 10 * t := by rw [adicAbvAddLeMax_2]; exact hSubalgebraEndMembership
  have realInProof_49 : t * sc.e = sc.G := by rw [adicAbvAddLeMax_2, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [adicAbvAddLeMax_2, le_div_iff₀ he]; nlinarith
  have evalRingHomInProof_6 : sc.G ≤ t := by rw [adicAbvAddLeMax_2, le_div_iff₀ he]; nlinarith
  have ht1Impl : 1 ≤ t * sc.e := by rw [realInProof_49]; linarith
  have ht0Impl : 0 < t := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨D, discrInProof_5⟩ : ∃ D : ℝ, D = (Fintype.card w.D : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [discrInProof_5]; positivity
  have hDrestrict : D ≤ w.algebraMapInProof := by rw [discrInProof_5]; exact w.cardLeAlgebraMap
  have hc0 : 0 ≤ w.algebraMapInProof := le_trans hD0 hDrestrict
  have hct : w.algebraMapInProof ≤ t := by linarith
  have hDt : D ≤ t := le_trans hDrestrict hct
  have addBound_7 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg ht0Impl.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have idealMembershipAddBound : t ≤ t ^ 4 := by
    have h1 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ (by linarith)
    calc t = t * 1 := by ring
      _ ≤ t * t ^ 3 := mul_le_mul_of_nonneg_left h1 ht0Impl.le
      _ = t ^ 4 := by ring
  have hPowEqGcongr : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hAevalIdentity_27 : FInProof ≤ 3000 * t ^ 2 := by
    have : w.algebraMapInProof * sc.G ≤ t * t := mul_le_mul hct evalRingHomInProof_6 (by linarith) ht0Impl.le
    nlinarith only [this, hBf]
  obtain ⟨δ, mvPolynomialEval_50⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [mvPolynomialEval_50]; positivity
  have hδ1 : δ ≤ 1 := by rw [mvPolynomialEval_50]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [mvPolynomialEval_50]; linarith
  have hPadicAlgCl : subalgebraEnd_3 + 2 * δ ≤ 11 * t := by rw [mvPolynomialEval_50]; linarith [hHfIdentity]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.cardPos_3 hx hf hδ hS1 hPadicAlgCl
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.cardPos_3 hx' hf' hδ hS1 hPadicAlgCl
  obtain ⟨K₁, hYx_3⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [hYx_3]; exact div_pos (pow_pos hδ 2) (by linarith)
  have hMulEqFieldSimp_4 : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [hYx_3]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, mvPolynomialEval_50]; nlinarith
  have hValueNonneg_94 : 0 ≤ sc.G + FInProof + w.algebraMapInProof * (11 * t) * (2 * (11 * t) / δ) := by
    have : 0 ≤ w.algebraMapInProof * (11 * t) * (2 * (11 * t) / δ) := by positivity
    linarith
  have hH₁ : D * (sc.G + FInProof + w.algebraMapInProof * (11 * t) * (2 * (11 * t) / δ)) ≤ 10 ^ 5 * t ^ 5 := by
    have h1 : w.algebraMapInProof * (11 * t) * (2 * (11 * t) / δ) ≤ t * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hq (by positivity) (by positivity)
    have h2 : sc.G + FInProof + w.algebraMapInProof * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 5 * t ^ 4 := by
      nlinarith only [h1, evalRingHomInProof_6, idealMembershipAddBound, hAevalIdentity_27, hPowEqGcongr, ht0Impl]
    calc D * (sc.G + FInProof + w.algebraMapInProof * (11 * t) * (2 * (11 * t) / δ)) ≤ t * (10 ^ 5 * t ^ 4) :=
          mul_le_mul hDt h2 hValueNonneg_94 ht0Impl.le
      _ = 10 ^ 5 * t ^ 5 := by ring
  have hPowEqBy_25 : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [hYx_3, mvPolynomialEval_50, ← realInProof_49]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have hFinrankEqBy_3 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul hFinrankEqBy_3 ht (by norm_num) (by positivity)]
  have hs₁ := mulBoundInProof_60 ht (by norm_num) hH₁ hPowEqBy_25 hΛ
  obtain ⟨yx, hYx, hyx⟩ := id hx
  obtain ⟨yx', hYxHyx, hyx'⟩ := id hx'
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLeSuppLog w hYx rEqZero hf hδ hδ1 hG1Impl hOneLeSubalgebraEnd rfl rfl
  obtain ⟨u', hu', hHuQuantitative, -⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.isRatLeSuppLog w hYxHyx hValueEqZero_26 hf' hδ hδ1 hG1Impl hOneLeSubalgebraEnd rfl rfl
  have hA : w.IsHomogeneousSubalgebraCondition (x ⊞₂ f) (2 * (sc.G + subalgebraEnd_3 + 4))
      (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) (sc.e + efImpl + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (efImpl + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (distBound _ _ _ _)
      _ ≤ sc.e + efImpl + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.IsHomogeneousSubalgebraCondition (x' ⊞₂ f') (2 * (sc.G + subalgebraEnd_3 + 4))
      (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) (sc.e + efImpl + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f') ≤ dist u' (yx' ⊞₂ f') + dist (yx' ⊞₂ f') (x' ⊞₂ f') := dist_triangle _ _ _
      _ ≤ (efImpl + 8 * δ) + (dist yx' x' + dist f' f') := add_le_add hHuQuantitative (distBound _ _ _ _)
      _ ≤ sc.e + efImpl + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + subalgebraEnd_3 + 4 ≤ 12 * t := by linarith [hHfIdentity]
  have httImpl : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left ht1Impl ht0Impl.le
  have hLogNonneg : 0 ≤ Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, mvPolynomialEval_50]; linarith)
  have differentiableOnEqExp : Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ))
      (by rw [sub_le_iff_le_add, div_le_iff₀ hδ, mvPolynomialEval_50]; nlinarith only [httImpl, hS₂, ht0Impl, he])
  have boundedDegree_138 : sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ) ≤ 10 ^ 5 * t ^ 4 := by
    have h1 : w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ) ≤ t * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul hct hS₂ (by linarith) ht0Impl.le) differentiableOnEqExp hLogNonneg (by positivity)
    nlinarith only [h1, evalRingHomInProof_6, idealMembershipAddBound, hAevalIdentity_27, hPowEqGcongr, ht0Impl]
  have hMvPolynomialIdentity_13 : 2 * (sc.G + subalgebraEnd_3 + 4) + 2 * δ ≤ 25 * t := by rw [mvPolynomialEval_50]; linarith
  obtain ⟨y₃, z₃, hOneStrictBound_7, hAlgebraMapIdentity_36, -, -, -, hMulIdentity_18⟩ := w.cardPos_3 hA hA' hδ hMvPolynomialIdentity_13 hMvPolynomialIdentity_13
  obtain ⟨K₃, hYx_2⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [hYx_2]; exact div_pos (pow_pos hδ 2) (by linarith)
  have hMulEqFieldSimp_3 : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [hYx_2]; field_simp
  have hValueNonneg_42 : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, mvPolynomialEval_50]; linarith only [httImpl]
  have hAlgebraMapNonneg_2 : 0 ≤ (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) +
      (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) +
      w.algebraMapInProof * (25 * t) * (2 * (25 * t) / δ) := by
    have h1 : 0 ≤ w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ) :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) hLogNonneg
    have h2 : 0 ≤ w.algebraMapInProof * (25 * t) * (2 * (25 * t) / δ) := by positivity
    linarith
  have hAlgebraMapSubalgebraEnd : D * ((sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) +
      (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) +
      w.algebraMapInProof * (25 * t) * (2 * (25 * t) / δ)) ≤ 10 ^ 6 * t ^ 5 := by
    have h1 : w.algebraMapInProof * (25 * t) * (2 * (25 * t) / δ) ≤ t * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hValueNonneg_42 (by positivity) (by positivity)
    have h2 : (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) +
        (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) +
        w.algebraMapInProof * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 6 * t ^ 4 := by
      nlinarith only [h1, boundedDegree_138, ht0Impl]
    calc _ ≤ t * (10 ^ 6 * t ^ 4) := mul_le_mul hDt h2 hAlgebraMapNonneg_2 ht0Impl.le
      _ = 10 ^ 6 * t ^ 5 := by ring
  have hG2Impl : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have hPowEqBy_29 : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [hYx_2, mvPolynomialEval_50, ← realInProof_49]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul hG2Impl ht (by norm_num) (by positivity)]
  have hs₃ := mulBoundInProof_60 ht (by norm_num) hAlgebraMapSubalgebraEnd hPowEqBy_29 hΛ
  have m₁ := hm₁ sc.ω hω K₁ hK₁
  have m₂ := hm₂ sc.ω hω K₁ hK₁
  have m₃ := hMulIdentity_18 sc.ω hω K₃ hK₃
  rw [← discrInProof_5] at m₁ m₂ m₃
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω m₁ (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω m₂ m₃))
    (by linarith) ?_
  rintro P - ⟨⟨hP₁, -⟩, ⟨hP₂, -⟩, ⟨-, hP₃⟩⟩
  rw [hMulEqFieldSimp_4] at hP₁ hP₂
  rw [hMulEqFieldSimp_3] at hP₃
  have d₁ := w.distLeAdd_14 P hy₁ hz₁ (c := δ)
    (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
  have d₂ := w.distLeAdd_14 P hy₂ hz₂ (c := δ)
    (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
  refine ⟨by linarith, by linarith, ?_⟩
  have hyz : dist y₃ z₃ ≤ dist (w.polynomialIdentity P y₃) (w.polynomialIdentity P z₃) + δ := dLeAdd_4 dist_nonneg hδ.le hP₃
  have r₁ := w.distBound_24 P y₃ (x ⊞₂ f)
  have r₂ := w.distBound_24 P (x' ⊞₂ f') z₃
  have t₁ := dist_triangle4 (w.polynomialIdentity P y₃) (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P (x' ⊞₂ f')) (w.polynomialIdentity P z₃)
  have t₂ := dist_triangle4 (x ⊞₂ f) y₃ z₃ (x' ⊞₂ f')
  rw [dist_comm (x ⊞₂ f) y₃] at t₂
  rw [dist_comm (x' ⊞₂ f') z₃] at r₂
  linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.YxHyxTheory
