module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSuppLog
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd3

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

private theorem mulBoundInProof_234 {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 5)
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

theorem PairMemDomUpperData.distLeAdd_14 (P : Nat.Primes) {x f y z : w.W.M.F} {a b c : ℝ} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.polynomialIdentity P (y ⊞₂ z)) (w.polynomialIdentity P y ⊞₂ w.polynomialIdentity P z) ≤ c) :
    dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.distBound_24 P _ _) (le_trans (distBound _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 : dist (w.polynomialIdentity P y ⊞₂ w.polynomialIdentity P z) (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P f) ≤ a + b :=
    le_trans (distBound _ _ _ _)
      (add_le_add (le_trans (w.distBound_24 P _ _) hy) (le_trans (w.distBound_24 P _ _) hz))
  calc dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P f)
      ≤ dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P (y ⊞₂ z)) +
          dist (w.polynomialIdentity P (y ⊞₂ z)) (w.polynomialIdentity P y ⊞₂ w.polynomialIdentity P z) +
          dist (w.polynomialIdentity P y ⊞₂ w.polynomialIdentity P z) (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

theorem PairMemDomUpperData.distLeAdd_2 (sc : ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData) (hω : w.subalgebraInProof sc.ω) (hc : w.algebraMapInProof ≤ sc.T) {x x' f : w.W.M.F}
    {subalgebraEnd_3 FInProof specCommRingCat_9 : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x sc.G sc.G sc.e) (hx' : w.IsHomogeneousSubalgebraCondition x' sc.G sc.G sc.e) (rEqZero : f.firstMoment = 0)
    (hf : w.IsHomogeneousSubalgebraCondition f subalgebraEnd_3 FInProof sc.e) (hOneLeSubalgebraEnd : 1 ≤ subalgebraEnd_3) (hSubalgebraEndMembership : subalgebraEnd_3 ≤ 10 * (sc.G / sc.e)) (hValueNonneg_83 : 0 ≤ FInProof)
    (hBf : FInProof ≤ 3000 * w.algebraMapInProof * sc.G)
    (h : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P f) (w.polynomialIdentity P x' ⊞₂ w.polynomialIdentity P f) ≤ specCommRingCat_9) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ specCommRingCat_9 + 20 * sc.e := by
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
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.cardPos_3 hx' hf hδ hS1 hPadicAlgCl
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
  have hs₁ := mulBoundInProof_234 ht (by norm_num) hH₁ hPowEqBy_25 hΛ
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2 + D * (sc.G + FInProof + w.algebraMapInProof * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      D * (sc.G + FInProof + w.algebraMapInProof * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P =>
        dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P (x' ⊞₂ f)) ≤ specCommRingCat_9 + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω hω K₁ hK₁
    have m₂ := hm₂ sc.ω hω K₁ hK₁
    rw [← discrInProof_5] at m₁ m₂
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [hMulEqFieldSimp_4] at hP₁ hP₂
    have d₁ := w.distLeAdd_14 P hy₁ hz₁ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    have d₂ := w.distLeAdd_14 P hy₂ hz₂ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    calc dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P (x' ⊞₂ f))
        ≤ dist (w.polynomialIdentity P (x ⊞₂ f)) (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P f) +
            dist (w.polynomialIdentity P x ⊞₂ w.polynomialIdentity P f) (w.polynomialIdentity P x' ⊞₂ w.polynomialIdentity P f) +
            dist (w.polynomialIdentity P x' ⊞₂ w.polynomialIdentity P f) (w.polynomialIdentity P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + specCommRingCat_9 +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.polynomialIdentity P x' ⊞₂ w.polynomialIdentity P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = specCommRingCat_9 + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, hYx, hyx⟩ := id hx
  obtain ⟨yx', hYxHyx, hyx'⟩ := id hx'
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := isRatLeSuppLog w hYx rEqZero hf hδ hδ1 hG1Impl hOneLeSubalgebraEnd rfl rfl
  obtain ⟨u', hu', hHuQuantitative, -⟩ := isRatLeSuppLog w hYxHyx rEqZero hf hδ hδ1 hG1Impl hOneLeSubalgebraEnd rfl rfl
  have hA : w.IsHomogeneousSubalgebraCondition (x ⊞₂ f) (2 * (sc.G + subalgebraEnd_3 + 4))
      (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (distBound _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.IsHomogeneousSubalgebraCondition (x' ⊞₂ f) (2 * (sc.G + subalgebraEnd_3 + 4))
      (sc.G + FInProof + w.algebraMapInProof * (sc.G + subalgebraEnd_3 + 4) * Real.log (2 * (sc.G + subalgebraEnd_3 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add hHuQuantitative (distBound _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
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
  have hs₃ := mulBoundInProof_234 ht (by norm_num) hAlgebraMapSubalgebraEnd hPowEqBy_29 hΛ
  have key := w.distLeSqrt hA hA' hδ hMvPolynomialIdentity_13 hMvPolynomialIdentity_13 hK₃ sc.ω hω hDepGtIdentity
    (by rw [← discrInProof_5]; linarith)
  rw [hMulEqFieldSimp_3, Real.sqrt_sq hδ.le] at key
  rw [mvPolynomialEval_50] at key
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
