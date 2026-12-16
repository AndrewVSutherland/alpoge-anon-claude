module

public import P.LogMeasureWeights.ConePointAverages.RangeMeasurePrime
public import P.LogMeasureWeights.WeightFamilyBounds.MeasurePrimeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a c : ℕ → ℝ → ℝ≥0}

omit [Fact (Nat.Prime p)] in
private theorem subLeCard_10 (hk : 1 ≤ N.card) (m : ℕ) (μ : ℝ) :
    (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ - c m μ : ℝ≥0) : ℝ) := by
  unfold toNNRealMin
  simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
  set D : ℝ := ((a m μ - c m μ : ℝ≥0) : ℝ) with hD
  have hD0 : 0 ≤ D := NNReal.coe_nonneg _
  have hk0Impl : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hinImpl : N.card * (2 * min D μ - D) - 2 * μ ≤ N.card * D := by
    rcases le_or_gt 0 μ with h | h
    · have : 2 * min D μ - D ≤ D := by have := min_le_left D μ; linarith
      nlinarith
    · have hm : min D μ = μ := min_eq_right (by linarith)
      rw [hm]
      have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast hk
      nlinarith
  rcases le_total 0 (N.card * (2 * min D μ - D) - 2 * μ) with h | h
  · rw [Real.coe_toNNReal _ h]; exact hinImpl
  · rw [Real.toNNReal_of_nonpos h]; simp only [NNReal.coe_zero]; positivity

omit [Fact (Nat.Prime p)] in
private theorem genIdentity_11 (hk : 3 ≤ N.card) {matrixInProof_20 lo hi : ℝ} (m : ℕ) (μ : ℝ) (hMatrixBound_2 : (a m μ : ℝ) ≤ matrixInProof_20)
    (hca : c m μ ≤ a m μ)
    (hMatrixBound : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) :
    N.card * lo * (a m μ : ℝ) - matrixInProof_20 ^ 2 ≤
      lo * ((((∑ _v ∈ N, (a m μ + c m μ)) - toNNRealMin N ((fun _ => a) - fun _ => c) m μ) / 2 : ℝ≥0) : ℝ) +
        (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) * ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) := by
  have hk1Impl : 1 ≤ N.card := by omega
  have hMulNonneg : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hMeasurable_2 : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca
  have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
  have hsum : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) = N.card * ((a m μ : ℝ) + c m μ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_cases hd : (a m μ : ℝ) - c m μ = 0
  · have hac : a m μ = c m μ := by
      have : (a m μ : ℝ) = c m μ := by linarith
      exact_mod_cast this
    have hG : toNNRealMin N ((fun _ => a) - fun _ => c) m μ = 0 := by
      have h := subLeCard_10 (N := N) (a := a) (c := c) hk1Impl m μ
      rw [hac, tsub_self, NNReal.coe_zero, mul_zero] at h
      exact_mod_cast le_antisymm h (NNReal.coe_nonneg _)
    rw [hG, tsub_zero, NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_div, hsum, hac]
    have hB : 0 ≤ matrixInProof_20 ^ 2 := sq_nonneg _
    norm_num
    nlinarith
  · obtain ⟨⟨hMemFilterDistinct, formHeightInProof_9⟩, hd1Impl, hd2Impl⟩ := hMatrixBound hd
    have hμ0 : 0 < μ := lt_of_lt_of_le hlo hMemFilterDistinct
    set D : ℝ := (a m μ : ℝ) - c m μ with hD
    have hDrestrict : ((a m μ - c m μ : ℝ≥0) : ℝ) = D := NNReal.coe_sub hca
    have hAddBound_22 : 2 * μ ≤ N.card * D := by
      have hkInProof : (0 : ℝ) < N.card := by linarith
      rw [div_le_iff₀ hkInProof] at hd1Impl
      linarith
    have hG : (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) = N.card * D - 2 * μ := by
      unfold toNNRealMin
      simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
      rw [hDrestrict, min_eq_left hd2Impl]
      rw [Real.coe_toNNReal _ (by nlinarith)]
      ring
    have hDetEqBy : toNNRealMin N ((fun _ => a) - fun _ => c) m μ ≤ ∑ _v ∈ N, (a m μ + c m μ) := by
      rw [← NNReal.coe_le_coe, hG, hsum]
      nlinarith
    have hminImpl : ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) = lo := by
      rw [min_eq_left (Real.toNNReal_le_toNNReal hMemFilterDistinct), Real.coe_toNNReal _ hlo.le]
    rw [hminImpl, NNReal.coe_div, NNReal.coe_sub hDetEqBy, hG, hsum]
    norm_num
    have hlB : lo * μ ≤ matrixInProof_20 ^ 2 := by nlinarith
    nlinarith

private theorem measurableSetInProof_19 : MeasurableSet (windowRange p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (filterIndicatorPrime (p := p)).1.1

private theorem integrableGtVolume {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ} (hfb : ∀ μ, (f μ : ℝ) ≤ B) :
    Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ)) (logMeasure p) := by
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  have hm : Measurable fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) := (hf.indicator measurableSetInProof_19).coe_nnreal_real
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ ZeroFreeHalfPlane.aevalEqRange p f μ := NNReal.coe_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact hfb μ
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero]
    exact (NNReal.coe_nonneg _).trans (hfb μ)

private theorem integrableGtMeasure_11 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hfb : ∀ μ, (f μ : ℝ) ≤ B) (hgb : ∀ μ, (g μ : ℝ) ≤ C) :
    Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p g μ) (logMeasure p) := by
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  have hm : Measurable fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p g μ :=
    ((hf.indicator measurableSetInProof_19).coe_nnreal_real).mul ((hg.indicator measurableSetInProof_19).coe_nnreal_real)
  have hB : 0 ≤ B := (NNReal.coe_nonneg _).trans (hfb 0)
  have hC : 0 ≤ C := (NNReal.coe_nonneg _).trans (hgb 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (B * C) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) ≤ B := by
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact hfb μ
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, hB]
  have h2 : (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) ≤ C := by
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact hgb μ
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, hC]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) hB

omit [Fact (Nat.Prime p)] in
private theorem measurableGtCone (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable (toNNRealMin N ((fun _ => a) - fun _ => c) m) := by
  unfold toNNRealMin
  simp only [Pi.sub_apply]
  have hd : Measurable fun μ => ((a m μ - c m μ : ℝ≥0) : ℝ) := ((ha m).sub (hc m)).coe_nnreal_real
  fun_prop

omit [Fact (Nat.Prime p)] in
private theorem measurableGtSum_2 (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable fun μ => ((∑ _v ∈ N, (a m μ + c m μ)) - toNNRealMin N ((fun _ => a) - fun _ => c) m μ) / 2 := by
  have hg := measurableGtCone (N := N) ha hc m
  have hs : Measurable fun μ => ∑ _v ∈ N, (a m μ + c m μ) :=
    Finset.measurable_sum N fun _ _ => (ha m).add (hc m)
  exact (hs.sub hg).div_const _

private theorem cardLeMeasurePrime (charZeroSubEqZero : ∀ m, Measurable (a m)) (hmcImpl : ∀ m, Measurable (c m)) (hk : 3 ≤ N.card)
    {matrixInProof_20 lo hi : ℝ} (hMatrixBound_2 : ∀ m μ, (a m μ : ℝ) ≤ matrixInProof_20) (hca : ∀ m μ, c m μ ≤ a m μ)
    (hMatrixBound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) (m : ℕ) :
    N.card * lo * weightMass p (ZeroFreeHalfPlane.aevalEqRange p (a m)) - matrixInProof_20 ^ 2 * Real.log p ≤
      lo * weightMass p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N (fun _ => a) (fun _ => c) m)) +
        weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min lo.toNNReal μ.toNNReal) := by
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  have hk1Impl : 1 ≤ N.card := by omega
  have hMulNonneg : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := (NNReal.coe_nonneg _).trans (hMatrixBound_2 0 0)
  have hG : ∀ μ, (toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * matrixInProof_20 := fun μ => by
    refine (subLeCard_10 hk1Impl m μ).trans (mul_le_mul_of_nonneg_left ?_ hMulNonneg)
    rw [NNReal.coe_sub (hca m μ)]
    have := NNReal.coe_nonneg (c m μ)
    linarith [hMatrixBound_2 m μ]
  have hS : ∀ μ, (coneInProof_7 N (fun _ => a) (fun _ => c) m μ : ℝ) ≤ N.card * (2 * matrixInProof_20) := fun μ => by
    unfold coneInProof_7
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
      rw [NNReal.coe_div]
      have h1 : ((∑ _v ∈ N, (a m μ + c m μ)) - toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) ≤
          ∑ _v ∈ N, (a m μ + c m μ) := tsub_le_self
      have h2 : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) ≤ N.card * (2 * matrixInProof_20) := by
        simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
        have := hMatrixBound_2 m μ
        have : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca m μ
        nlinarith
      have h3 : (((∑ _v ∈ N, (a m μ + c m μ)) - toNNRealMin N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) : ℝ) ≤
          N.card * (2 * matrixInProof_20) := (NNReal.coe_le_coe.2 h1).trans h2
      have h4 := NNReal.coe_nonneg ((∑ _v ∈ N, (a m μ + c m μ)) - toNNRealMin N ((fun _ => a) - fun _ => c) m μ)
      rw [NNReal.coe_ofNat]
      linarith
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero]; positivity
  have hM : ∀ μ : ℝ, ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) ≤ lo := fun μ => by
    have := NNReal.coe_le_coe.2 (min_le_left lo.toNNReal μ.toNNReal)
    rwa [Real.coe_toNNReal _ hlo.le] at this
  have hmSImpl : Measurable (coneInProof_7 N (fun _ => a) (fun _ => c) m) :=
    (measurableGtSum_2 (N := N) charZeroSubEqZero hmcImpl m).indicator measurableSetInProof_19
  have hmM : Measurable fun μ : ℝ => min lo.toNNReal μ.toNNReal := by fun_prop
  have i1Impl := integrableGtVolume (p := p) (charZeroSubEqZero m) (hMatrixBound_2 m)
  have i2Impl := integrableGtVolume (p := p) hmSImpl hS
  have i3Impl := integrableGtMeasure_11 (p := p) (measurableGtCone (N := N) charZeroSubEqZero hmcImpl m) hmM hG hM
  have hconst : ∫ _μ, matrixInProof_20 ^ 2 ∂logMeasure p = matrixInProof_20 ^ 2 * Real.log p := by
    simp only [integral_const, smul_eq_mul, ZeroFreeHalfPlane.ComplexCarrier.measureEqLog]
    ring
  unfold weightMass weightInner
  calc N.card * lo * ∫ μ, (ZeroFreeHalfPlane.aevalEqRange p (a m) μ : ℝ) ∂logMeasure p - matrixInProof_20 ^ 2 * Real.log p
      = ∫ μ, (N.card * lo * (ZeroFreeHalfPlane.aevalEqRange p (a m) μ : ℝ) - matrixInProof_20 ^ 2) ∂logMeasure p := by
        rw [integral_sub (i1Impl.const_mul _) (integrable_const _), integral_const_mul, hconst]
    _ ≤ ∫ μ, (lo * (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N (fun _ => a) (fun _ => c) m) μ : ℝ) +
          (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
            ZeroFreeHalfPlane.aevalEqRange p (fun μ => min lo.toNNReal μ.toNNReal) μ) ∂logMeasure p := by
        refine integral_mono ((i1Impl.const_mul _).sub (integrable_const _)) ((i2Impl.const_mul _).add i3Impl) fun μ => ?_
        by_cases hμ : μ ∈ windowRange p
        · simp only [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
          exact genIdentity_11 hk m μ (hMatrixBound_2 m μ) (hca m μ) (hMatrixBound m μ) hlo hlh hhi
        · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero, mul_zero, add_zero]
          nlinarith [sq_nonneg matrixInProof_20]
    _ = _ := by rw [integral_add (i2Impl.const_mul _) i3Impl, integral_const_mul]

private theorem measurePrimeBound_2 {f : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    weightMass p (ZeroFreeHalfPlane.aevalEqRange p f) ≤ B * Real.log p := by
  have := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure (p := p)
  have hc : ∫ _μ, B ∂logMeasure p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, ZeroFreeHalfPlane.ComplexCarrier.measureEqLog]
    ring
  unfold weightMass
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact hf μ
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, hB]

theorem cardLeToNNReal_2 {n : ℕ} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {T matrixInProof_20 lo hi : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hMatrixBound_2 : ∀ m μ, (a m μ : ℝ) ≤ matrixInProof_20)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) :
    N.card * lo * eNNRealLeMetric p n a - 10 * matrixInProof_20 ^ 2 * T ≤
      (lo.toNNReal : ℝ) * eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m))
          (ZeroFreeHalfPlane.aevalEqRange p fun μ => min lo.toNNReal μ.toNNReal) -
        3 * (lo.toNNReal : ℝ) * rangeMeasurePrime p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hk1Impl : 1 ≤ N.card := by omega
  have hMulNonneg : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := (NNReal.coe_nonneg _).trans (hMatrixBound_2 0 0)
  have differentiableOnEqExp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [Real.coe_toNNReal _ hlo.le]
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) =>
    cardLeMeasurePrime (N := N) (p := p) ha.1 hc.1 hk hMatrixBound_2 hca hMatrixBound hlo hlh hhi m
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hENNRealGt : eNNRealLeMetric p n a = ∑ i ∈ Finset.range n, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := rfl
  have hMeasurable : eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) =
      ∑ i ∈ Finset.range n, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N (fun _ => a) (fun _ => c) i)) := rfl
  have hL1Impl : (n : ℝ) * (matrixInProof_20 ^ 2 * Real.log p) ≤ matrixInProof_20 ^ 2 * T := by nlinarith [sq_nonneg matrixInProof_20]
  have hGLeM : rangeMeasurePrime p n N (fun _ => a) (fun _ => c) ≤ N.card * matrixInProof_20 * T := by
    unfold rangeMeasurePrime
    calc ∑ m ∈ Finset.range n, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (toNNRealMin N ((fun _ => a) - fun _ => c) m))
        ≤ ∑ _m ∈ Finset.range n, N.card * matrixInProof_20 * Real.log p := Finset.sum_le_sum fun m _ =>
          measurePrimeBound_2 (by positivity) fun μ => (subLeCard_10 hk1Impl m μ).trans (by
            rw [NNReal.coe_sub (hca m μ)]
            have := NNReal.coe_nonneg (c m μ)
            nlinarith [hMatrixBound_2 m μ])
      _ = N.card * matrixInProof_20 * (n * Real.log p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ N.card * matrixInProof_20 * T := by gcongr
  have hL2 : 3 * lo * rangeMeasurePrime p n N (fun _ => a) (fun _ => c) / (N.card - 2) ≤ 9 * matrixInProof_20 ^ 2 * T := by
    have hk2Impl : (0 : ℝ) < N.card - 2 := by linarith
    rw [div_le_iff₀ hk2Impl]
    have h1 : 3 * lo * rangeMeasurePrime p n N (fun _ => a) (fun _ => c) ≤ 3 * lo * (N.card * matrixInProof_20 * T) := by
      gcongr
    have h2 : lo * N.card ≤ 3 * matrixInProof_20 * (N.card - 2) := by nlinarith
    have hMulLeT_2 : 0 ≤ matrixInProof_20 * T := by positivity
    nlinarith
  have hC : ∑ x ∈ Finset.range n, lo * weightMass p (ZeroFreeHalfPlane.aevalEqRange p (coneInProof_7 N (fun _ => a) (fun _ => c) x)) =
      lo * eNNRealLeMetric p n (coneInProof_7 N (fun _ => a) fun _ => c) := by rw [hMeasurable, Finset.mul_sum]
  rw [hC, ← hENNRealGt] at hsum
  linarith

end ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory
