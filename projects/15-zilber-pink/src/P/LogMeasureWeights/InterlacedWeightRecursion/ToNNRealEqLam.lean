module
public import P.LogMeasureWeights.InterlacedWeightRecursion.LamKPos
public import P.LogMeasureWeights.InterlacedWeightRecursion.RangeMeasurePrime
public import P.LogMeasureWeights.ConePointAverages.CardGam
public import P.LogMeasureWeights.InterlacedWeightRecursion.MvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.ToNNRealZeroKPosTheory
open Cone

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private theorem addLeN_3 (h : LamValuePosKPosLamData t lam e S k i₀ n om) : i₀ + 3 ≤ n := by
  have h1 := h.hNBound
  have h2 : 0 < 1 / (2 * e) := by have := h.valuePos; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

private theorem valueNonneg_261 {e al primrecGtUnpair_2 : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : SpaceIsCompactCondition.OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (j : ℕ) :
    0 ≤ SpaceIsCompactCondition.a' e al primrecGtUnpair_2 ω n j := by
  unfold SpaceIsCompactCondition.a'
  have h1 := H.hValueNonneg_9 j
  have h2 := (SpaceIsCompactCondition.addNonneg H j).1
  linarith

private theorem valueNonneg_177 {e al primrecGtUnpair_2 : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : SpaceIsCompactCondition.OrderReductionHypotheses e al primrecGtUnpair_2 ω n i₀) (j : ℕ) :
    0 ≤ SpaceIsCompactCondition.c' e al primrecGtUnpair_2 ω n j := by
  unfold SpaceIsCompactCondition.c'
  have h1 := H.hValueNonneg_9 j
  have h2 := (SpaceIsCompactCondition.addNonneg H j).1
  have h3 := (SpaceIsCompactCondition.addNonneg H j).2.1
  linarith

private theorem toNNRealIdentity_17 {x : ℝ} (hx : 1 / 2 ≤ x) : x.toNNReal = (x - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ x - 1 / 2 := by linarith
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ x)]
  ring

private theorem minIdentity_8 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ min A ((A + C) / 2)) :
    min A.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (min A ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ min A ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem maxIdentity_57 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ max C ((A + C) / 2)) :
    max C.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (max C ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ max C ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_max, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem maxEqLam {k t lam μ a b : ℝ} (ht : 0 < t) (hlam : lam = k * t) (hLamNonneg_2 : 0 < lam) :
    max (k * (2 * min (t * a - t * b) μ - (t * a - t * b)) - 2 * μ) 0 =
      lam * max (2 * min (a - b) (μ / t) - (a - b) - 2 * (μ / lam)) 0 := by
  have h1 : min (t * a - t * b) μ = t * min (a - b) (μ / t) := by
    rw [mul_min_of_nonneg _ _ ht.le]
    congr 1
    · ring
    · field_simp
  have zeroLeCardDistinct : k * t ≠ 0 := by rw [← hlam]; exact hLamNonneg_2.ne'
  rw [h1, mul_max_of_nonneg _ _ hLamNonneg_2.le, mul_zero]
  congr 1
  have hk0Impl : k ≠ 0 := left_ne_zero_of_mul zeroLeCardDistinct
  have ht0Impl : t ≠ 0 := ht.ne'
  rw [hlam]
  field_simp

theorem coneEqLam_2 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    minInProof_4 (mvPolynomialInlIdentityMem t lam e om n) (subringMvPowerSeries_2 t lam e om n) i μ = lamInProof_10 t lam e om n i μ + elimEqMatrix (n + 1) Set.univ i μ / 2 := by
  have H := orderReductionHypothesesCoeffGt h hμ
  have hn := addLeN_3 h
  cases i with
  | zero =>
    have h1 := (SpaceIsCompactCondition.addBound_57 H 0 (by omega)).1
    simp only [minInProof_4, mvPolynomialInlIdentityMem, lamInProof_10, mulEqDiagonal, ite_eq_left hμ, ite_eq_left (Nat.zero_le n), ite_eq_left (show 0 < n by omega), elimEqMatrix,
      ite_eq_left (show 0 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
    have e0 : SpaceIsCompactCondition.minInProof_2 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n 0 = SpaceIsCompactCondition.a' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n 0 := rfl
    rw [e0] at h1 ⊢
    exact toNNRealIdentity_17 h1
  | succ m =>
    have e1 : SpaceIsCompactCondition.minInProof_2 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n (m + 1) =
        min (SpaceIsCompactCondition.a' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n (m + 1))
          ((SpaceIsCompactCondition.a' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n (m + 1) + SpaceIsCompactCondition.c' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n m) / 2) :=
      rfl
    rcases lt_trichotomy (m + 1) n with hm | hm | hm
    · have h1 := (SpaceIsCompactCondition.addBound_57 H (m + 1) hm).1
      simp only [minInProof_4, mvPolynomialInlIdentityMem, lamInProof_10, subringMvPowerSeries_2, mulEqDiagonal, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_left hm, ite_eq_left (show m < n by omega), elimEqMatrix,
        ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
      rw [e1] at h1 ⊢
      exact minIdentity_8 (valueNonneg_261 H _) (valueNonneg_177 H _) h1
    · have h1 : SpaceIsCompactCondition.minInProof_2 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n (m + 1) = 1 / 2 := by
        rw [hm]; exact SpaceIsCompactCondition.valuePosEq H
      rw [e1] at h1
      simp only [minInProof_4, mvPolynomialInlIdentityMem, lamInProof_10, subringMvPowerSeries_2, mulEqDiagonal, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_right (show ¬ m + 1 < n by omega),
        ite_eq_left (show m < n by omega), elimEqMatrix, ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ,
        Pi.one_apply, Real.toNNReal_zero, zero_add]
      rw [minIdentity_8 (valueNonneg_261 H _) (valueNonneg_177 H _) h1.ge, h1]
      simp
    · simp only [minInProof_4, mvPolynomialInlIdentityMem, lamInProof_10, mulEqDiagonal, ite_eq_left hμ, ite_eq_right (show ¬ m + 1 ≤ n by omega),
        ite_eq_right (show ¬ m + 1 < n by omega), elimEqMatrix, ite_eq_right (show ¬ m + 1 < n + 1 by omega), Real.toNNReal_zero,
        Pi.zero_apply]
      simp

theorem coneEqLam (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    maxInProof_33 (mvPolynomialInlIdentityMem t lam e om n) (subringMvPowerSeries_2 t lam e om n) i μ = lamInProof_11 t lam e om n i μ + elimEqMatrix n Set.univ i μ / 2 := by
  have H := orderReductionHypothesesCoeffGt h hμ
  by_cases hi : i < n
  · have h1 := (SpaceIsCompactCondition.addBound_57 H i hi).2.1
    simp only [maxInProof_33, mvPolynomialInlIdentityMem, subringMvPowerSeries_2, lamInProof_11, mulEqDiagonal, ite_eq_left hμ, ite_eq_left hi, ite_eq_left (show i + 1 ≤ n by omega), elimEqMatrix,
      Set.indicator_univ, Pi.one_apply]
    have e1 : SpaceIsCompactCondition.spanUniv_5 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i =
        max (SpaceIsCompactCondition.c' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i)
          ((SpaceIsCompactCondition.a' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n (i + 1) + SpaceIsCompactCondition.c' e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n i) / 2) :=
      rfl
    rw [e1] at h1 ⊢
    exact maxIdentity_57 (valueNonneg_261 H _) (valueNonneg_177 H _) h1
  · simp only [maxInProof_33, mvPolynomialInlIdentityMem, subringMvPowerSeries_2, lamInProof_11, mulEqDiagonal, ite_eq_left hμ, ite_eq_right hi, ite_eq_right (show ¬ i + 1 ≤ n by omega), elimEqMatrix,
      Real.toNNReal_zero, Pi.zero_apply]
    simp

private theorem toNNRealIdentity_23 {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - SpaceIsCompactCondition.polynomialMvPolynomial e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold SpaceIsCompactCondition.polynomialMvPolynomial
  congr 1
  ring

theorem lamIdentity_36 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    lamInProof_10 t lam e om n i μ - e.toNNReal = lamInProof_8 t lam e om n i μ ∧
      lamInProof_11 t lam e om n i μ - e.toNNReal = lamInProof_7 t lam e om n i μ := by
  by_cases hμ : 0 < μ
  · have H := orderReductionHypothesesCoeffGt h hμ
    by_cases hi : i < n
    · have hp := SpaceIsCompactCondition.maxIdentity_5 H i hi
      have h1 := SpaceIsCompactCondition.addBound_57 H i hi
      simp only [lamInProof_10, lamInProof_11, lamInProof_8, lamInProof_7, mulEqDiagonal, ite_eq_left hμ, ite_eq_left hi]
      exact ⟨toNNRealIdentity_23 h.valuePos.le h1.1 hp.1, toNNRealIdentity_23 h.valuePos.le h1.2.1 hp.2⟩
    · have hs := measurableConditionLam h
      rw [congrFun (hs.2.2.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.2.2.2.2.2 i (not_lt.1 hi)) μ]
      simp [lamInProof_10, lamInProof_11, mulEqDiagonal, hμ, hi]
  · simp [lamInProof_10, lamInProof_11, lamInProof_8, lamInProof_7, mulEqDiagonal, hμ]

theorem lamBound_6 (h : LamValuePosKPosLamData t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (lamInProof_6 t lam e om n i μ ≤ pS t lam e om n i μ ∧ pS t lam e om n (i + 1) μ ≤ lamInProof_6 t lam e om n i μ) ∧
    (lamInProof_7 t lam e om n i μ ≤ lamInProof_8 t lam e om n i μ ∧ lamInProof_8 t lam e om n (i + 1) μ ≤ lamInProof_7 t lam e om n i μ) ∧
    (lamInProof_11 t lam e om n i μ ≤ lamInProof_10 t lam e om n i μ ∧ lamInProof_10 t lam e om n (i + 1) μ ≤ lamInProof_11 t lam e om n i μ) ∧
    (ZeroFreeHalfPlane.toNNRealInProof_3 e om i μ ≤ ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t lam) e om i μ ∧
      ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t lam) e om (i + 1) μ ≤ ZeroFreeHalfPlane.toNNRealInProof_3 e om i μ) := by
  have H := orderReductionHypothesesCoeffGt h hμ
  have hu : lamInProof_11 t lam e om n i μ ≤ lamInProof_10 t lam e om n i μ ∧
      lamInProof_10 t lam e om n (i + 1) μ ≤ lamInProof_11 t lam e om n i μ := by
    have hs := measurableConditionLam_2 h
    by_cases hi : i < n
    · have h1 := SpaceIsCompactCondition.addBound_57 H i hi
      have c0 := (lamEqCoeffGt h hμ i).2.2.1 hi
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, c0.2.2.1, c0.2.2.2.1]
        linarith [h1.2.2.1]
      · by_cases hi1 : i + 1 < n
        · have c1 := (lamEqCoeffGt h hμ (i + 1)).2.2.1 hi1
          rw [← NNReal.coe_le_coe, c1.2.2.1, c0.2.2.2.1]
          linarith [h1.2.2.2]
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          exact zero_le
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      exact ⟨le_rfl, le_rfl⟩
  have hx := lamIdentity_36 h i μ
  have hx1 := lamIdentity_36 h (i + 1) μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := lamEqCoeffGt h hμ i
    have c1 := lamEqCoeffGt h hμ (i + 1)
    have hq := SpaceIsCompactCondition.addNonneg H i
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2.1]
      exact hq.2.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2.1]
      exact hq.2.2.2
  · rw [← hx.1, ← hx.2, ← hx1.1]
    exact ⟨tsub_le_tsub_right hu.1 _, tsub_le_tsub_right hu.2 _⟩
  · have hb := SpaceIsCompactCondition.addBound_79 H i
    have c0 := toNNRealEqCoeffGt t lam e om i μ
    have c1 := toNNRealEqCoeffGt t lam e om (i + 1) μ
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2]
      exact hb.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2]
      exact hb.2

theorem toNNRealEqLam {p : ℕ} [Fact p.Prime] (hw : IooCondition) (h : LamValuePosKPosLamData t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p) :
    toNNRealMin N (fun _ i μ => t.toNNReal * lamInProof_8 t lam e om n i μ - t.toNNReal * lamInProof_7 t lam e om n i μ) m μ =
      AeOfAllMinLtIffTheory.lamToNNReal_2 t lam e om n m μ := by
  have hμ0 : 0 < μ := by
    rw [hw.1 p] at hμ
    exact lt_trans one_pos hμ.1
  have H := orderReductionHypothesesCoeffGt h hμ0
  have hc := lamEqCoeffGt h hμ0 m
  have hx := (hc.2.2.1 hm).1
  have hy := (hc.2.2.1 hm).2.1
  have hb := toNNRealEqCoeffGt t lam e om m μ
  have hI := lamBound_6 h m hμ0
  have ht := h.valuePos_5
  have hlam : 0 < lam := by
    rw [h.univIdentity]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
    positivity
  have halImpl : coeffGt t μ = min 1 (μ / t) := by simp [coeffGt, minMax, max_eq_left hμ0.le]
  have hph : primrecGtUnpair_2 lam μ = μ / lam := by simp [primrecGtUnpair_2, maxLam, max_eq_left hμ0.le]
  have hMatrixBound := SpaceIsCompactCondition.maxEqAdd H m hm (div_nonneg hμ0.le ht.le) halImpl.symm
  unfold SpaceIsCompactCondition.d at hMatrixBound
  have hD : ((t.toNNReal * lamInProof_8 t lam e om n m μ - t.toNNReal * lamInProof_7 t lam e om n m μ : ℝ≥0) : ℝ) =
      t * SpaceIsCompactCondition.minInProof e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n m - t * SpaceIsCompactCondition.toNNRealInProof_9 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) n m := by
    rw [NNReal.coe_sub (by gcongr; exact hI.2.1.1), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
      hx, hy]
  have hR : ((pS t lam e om n m μ - lamInProof_6 t lam e om n m μ + ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t lam) e om m μ -
      ZeroFreeHalfPlane.toNNRealInProof_3 e om m μ : ℝ≥0) : ℝ) = SpaceIsCompactCondition.rankLeMinpoly e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) m +
        SpaceIsCompactCondition.mvPolynomialBound_3 e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) m - SpaceIsCompactCondition.toNNRealInProof_4 e (iioIffEval om μ) m := by
    rw [NNReal.coe_sub (le_trans hI.2.2.2.1 le_add_self), NNReal.coe_add, NNReal.coe_sub hI.1.1, hc.1, hc.2.1,
      hb.1, hb.2]
    unfold SpaceIsCompactCondition.p
    ring
  apply NNReal.eq
  simp only [toNNRealMin, AeOfAllMinLtIffTheory.lamToNNReal_2, AeOfAllMinLtIffTheory.lamInProof_19, AeOfAllMinLtIffTheory.toNNRealLam, AeOfAllMinLtIffTheory.toNNRealInProof_7]
  rw [Finset.sum_const, hN, nsmul_eq_mul, Real.coe_toNNReal', NNReal.coe_mul, Real.coe_toNNReal _ hlam.le, hR, hD,
    maxEqLam ht h.univIdentity hlam, ← hph, hMatrixBound]

end ZeroFreeHalfPlane.ToNNRealZeroKPosTheory
