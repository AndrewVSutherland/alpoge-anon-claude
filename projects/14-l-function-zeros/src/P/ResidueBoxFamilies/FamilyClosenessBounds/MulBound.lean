module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.HXApprox
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.MeasureIooLtTopOfForallSdiffEqZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

section Box

theorem foldrIdentity_29 (c : ℝ≥0) (l : List w.A.M.F) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, List.map_cons, boxIdentity, ih]

theorem spanIdentity_3 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) (c : ℝ≥0) :
    c • boxSum s u = boxSum s fun α => c • u α := by
  unfold boxSum
  rw [foldrIdentity_29, List.map_map]
  rfl

theorem distBound_94 {σ : Type} (l : List σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    push_cast
    linarith [distBound (u x) ((l.map u).foldr (· ⊞₂ ·) 0) (v x) ((l.map v).foldr (· ⊞₂ ·) 0), hd x]

theorem distBound_28 {σ : Type} (s : Finset σ) (u v : σ → w.A.M.F) {d : ℝ}
    (hd : ∀ i, dist (u i) (v i) ≤ d) : dist (boxSum s u) (boxSum s v) ≤ s.card * d := by
  unfold boxSum
  rw [← Finset.length_toList]
  exact distBound_94 _ u v hd

end Box

section EqSelfIffTrueSqrtEqZeroTheory

theorem mulIdentity_582 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    rangeIoi n (c • a) b = c * rangeIoi n a b := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem unfoldSumCongrEq (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : rangeIoi n a b = rangeIoi n b a := by
  unfold rangeIoi
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem mulIdentity_498 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    rangeIoi n a (c • b) = c * rangeIoi n a b := by
  rw [unfoldSumCongrEq, mulIdentity_582, unfoldSumCongrEq]

theorem integrableOnGtIoi_8 {a b : ℕ → ℝ → ℝ≥0} {lo : ℝ} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (ha1Impl : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hf : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ :=
    (((ha m).coe_nnreal_real).mul (hb m).coe_nnreal_real).div measurable_id
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioo 1 lo) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne hf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ1 : (1 : ℝ) < μ := hμ.1
    have h0 : 0 ≤ (a m μ : ℝ) * b m μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]
    have h2 : (a m μ : ℝ) * b m μ ≤ 1 * 1 :=
      mul_le_mul (by exact_mod_cast ha1Impl m μ) (by exact_mod_cast hb1 m μ) (NNReal.coe_nonneg _) zero_le_one
    linarith
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  have h0 : a m μ = 0 := by
    by_contra h
    exact hμ.2 (hs m μ h)
  simp [h0]

theorem addIdentity_348 (n : ℕ) (a a' b : ℕ → ℝ → ℝ≥0)
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0))
    (ha' : ∀ m, IntegrableOn (fun μ => (a' m μ : ℝ) * b m μ / μ) (Set.Ioi 0)) :
    rangeIoi n (a + a') b = rangeIoi n a b + rangeIoi n a' b := by
  unfold rangeIoi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (ha m) (ha' m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end EqSelfIffTrueSqrtEqZeroTheory

section ExpSymSubmoduleValuationSubringData

variable {sc : UltrafilterTendstoAtTopRepData}

theorem distLeSqrt_5 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (c : ℝ≥0) (J : w.AtTopMeasureCondition sc q a)
    (J' : w.AtTopMeasureCondition sc q (c • a)) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    dist (c • J.Y X) (J'.Y X) ≤ (1 + c) * (10 * √(sc.e * sc.T)) := by
  have h1 := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w J hX)
  have h2 := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w J' hX)
  have h3 := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.matrixLeDist_2 w J J' hX)
  rw [mulIdentity_582, mulIdentity_498] at h2
  rw [mulIdentity_498] at h3
  have he : 0 < sc.e := sc.valuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hc : (0 : ℝ) ≤ c := c.2
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ (1 + (c : ℝ)) * (10 * √(sc.e * sc.T)) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, mul_pow, mul_pow, mul_pow, hs]
  set G := rangeIoi sc.n a a
  set n1 := radius (J.Y X) ^ 2
  set n2Impl := radius (J'.Y X) ^ 2
  set i := conePairing (J.Y X) (J'.Y X)
  have k1Impl : (c : ℝ) ^ 2 * n1 ≤ (c : ℝ) ^ 2 * (G + 100 * sc.e * sc.T) :=
    mul_le_mul_of_nonneg_left (by linarith [h1.2]) (sq_nonneg _)
  have k3 : (c : ℝ) * ((c : ℝ) * G - 100 * sc.e * sc.T) ≤ (c : ℝ) * i :=
    mul_le_mul_of_nonneg_left (by linarith [h3.1]) hc
  nlinarith [k1Impl, k3, h2.2]

theorem addIdentity_334 (n : ℕ) (a b b' : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * a m μ / μ) (Set.Ioi 0))
    (hb' : ∀ m, IntegrableOn (fun μ => (b' m μ : ℝ) * a m μ / μ) (Set.Ioi 0)) :
    rangeIoi n a (b + b') = rangeIoi n a b + rangeIoi n a b' := by
  rw [unfoldSumCongrEq, addIdentity_348 n b b' a hb hb', unfoldSumCongrEq n b a, unfoldSumCongrEq n b' a]

theorem distLeMul_104 {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (lab_2 : w.AtTopMeasureCondition sc q a) (Jb : w.AtTopMeasureCondition sc q b)
    (J : w.AtTopMeasureCondition sc q (a + b)) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    dist (lab_2.Y X ⊞₂ Jb.Y X) (J.Y X) ≤ 30 * √(sc.e * sc.T) := by
  have ia := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrableOnGtIoi_8 (a := a) (b := c) lab_2.of_applyInProof.1 hc lab_2.le_one hc1 lab_2.supp
  have ib := fun (c : ℕ → ℝ → ℝ≥0) (hc : ∀ m, Measurable (c m)) (hc1 : ∀ m μ, c m μ ≤ 1) =>
    integrableOnGtIoi_8 (a := b) (b := c) Jb.of_applyInProof.1 hc Jb.le_one hc1 Jb.supp
  have uniformPoints_14 : rangeIoi sc.n (a + b) (a + b) =
      rangeIoi sc.n a a + rangeIoi sc.n a b + (rangeIoi sc.n b a + rangeIoi sc.n b b) := by
    rw [addIdentity_348 _ _ _ _ (ia _ J.of_applyInProof.1 J.le_one) (ib _ J.of_applyInProof.1 J.le_one),
      addIdentity_334 _ _ _ _ (ia _ lab_2.of_applyInProof.1 lab_2.le_one) (ib _ lab_2.of_applyInProof.1 lab_2.le_one),
      addIdentity_334 _ _ _ _ (ia _ Jb.of_applyInProof.1 Jb.le_one) (ib _ Jb.of_applyInProof.1 Jb.le_one)]
  have hRangeIoiIdentity_2 : rangeIoi sc.n (a + b) a = rangeIoi sc.n a a + rangeIoi sc.n b a :=
    addIdentity_348 _ _ _ _ (ia _ lab_2.of_applyInProof.1 lab_2.le_one) (ib _ lab_2.of_applyInProof.1 lab_2.le_one)
  have hRangeIoiIdentity_4 : rangeIoi sc.n (a + b) b = rangeIoi sc.n a b + rangeIoi sc.n b b :=
    addIdentity_348 _ _ _ _ (ia _ Jb.of_applyInProof.1 Jb.le_one) (ib _ Jb.of_applyInProof.1 Jb.le_one)
  have spanIdentityUniformPoints := unfoldSumCongrEq sc.n a b
  have n1 := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w lab_2 hX)
  have n2Impl := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w Jb hX)
  have toNNRealSubmodule := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w J hX)
  have oneBound_20 := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.matrixLeDist_2 w lab_2 Jb hX)
  have hAbsLeIdentity_16 := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.matrixLeDist_2 w J lab_2 hX)
  have hAbsLeIdentity_24 := abs_le.1 (PairMemDomUpperData.AtTopMeasureCondition.matrixLeDist_2 w J Jb hX)
  have prodMulDistribHprod := matrixBound (J.Y X) (lab_2.Y X) (Jb.Y X)
  have he : 0 < sc.e := sc.valuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hs : (√(sc.e * sc.T)) ^ 2 = sc.e * sc.T := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ 30 * √(sc.e * sc.T) := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).1 ?_
  rw [integrableOnEqIoi, powEqMatrix, matrixIdentity (lab_2.Y X ⊞₂ Jb.Y X), mul_pow, hs]
  linarith [n1.2, n2Impl.2, toNNRealSubmodule.2, oneBound_20.2, hAbsLeIdentity_16.1, hAbsLeIdentity_24.1]

theorem mulBoundInProof_306 (hT : TendstoNhdsCondition sc) {n : ℝ} (hn0Impl : 0 ≤ n) (hn : n ≤ sc.T ^ (1 / 1000 : ℝ)) :
    60 * n * √(sc.e * sc.T) ≤ oneInProof sc 1 * √n := by
  have coefficientNormInProof : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have he : 0 < sc.e := sc.valuePos
  have hLogBound_39 : n ≤ sc.T := by
    refine hn.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hE2Nonneg : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hT.2.2
    rw [Real.rpow_neg hLtOfLtOfLeIdentity.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hp : 0 < sc.T ^ 20 := by positivity
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have coefficientNormInProof_3 : sc.T ^ 5 ≤ sc.T ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hExpIdentity_6 : sc.e * sc.T ^ 5 ≤ 1 := (mul_le_mul_of_nonneg_left coefficientNormInProof_3 he.le).trans hE2Nonneg
  have hkeyImpl : (60 * √n * √(sc.e * sc.T)) ^ 2 ≤ (32 / sc.T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn0Impl, Real.sq_sqrt (by positivity), div_pow]
    rw [le_div_iff₀ (by positivity)]
    have h1 : n * (sc.e * sc.T) * sc.T ^ 2 ≤ sc.e * sc.T ^ 4 := by
      have : n * (sc.e * sc.T) * sc.T ^ 2 = n * (sc.e * sc.T ^ 3) := by ring
      rw [this, show sc.e * sc.T ^ 4 = sc.T * (sc.e * sc.T ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right hLogBound_39 (by positivity)
    have h2 : sc.e * sc.T ^ 4 * 100 ≤ 1 := by
      have : sc.e * sc.T ^ 4 * 100 ≤ sc.e * sc.T ^ 4 * sc.T := mul_le_mul_of_nonneg_left coefficientNormInProof (by positivity)
      have e' : sc.e * sc.T ^ 4 * sc.T = sc.e * sc.T ^ 5 := by ring
      linarith
    nlinarith [h1, h2]
  have hle : 60 * √n * √(sc.e * sc.T) ≤ 32 / sc.T :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hkeyImpl
  have hErrBound := AddLeftHconeTheory.leTransPowLePowRightLe hT
  have hsn : 0 ≤ √n := Real.sqrt_nonneg n
  calc 60 * n * √(sc.e * sc.T) = √n * (60 * √n * √(sc.e * sc.T)) := by
        linear_combination (-60 * √(sc.e * sc.T)) * Real.mul_self_sqrt hn0Impl
    _ ≤ √n * oneInProof sc 1 := mul_le_mul_of_nonneg_left (hle.trans hErrBound) hsn
    _ = oneInProof sc 1 * √n := mul_comm _ _

end ExpSymSubmoduleValuationSubringData

end ArtinLSeries.ResidueFamilyEstimates.MeasureIooLtTopOfForallSdiffEqZeroTheory
