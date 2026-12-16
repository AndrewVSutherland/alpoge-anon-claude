module
public import P.LogMeasureWeights.ConePointApproximation.ExistsOnePointSubfield
public import P.GaloisPrimeEstimates.TowerConstants.IoiBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.BoxTileEstimates.ClauseZeroTsubTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def coneInProof_21 (n : ℕ) (σ lo hi : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • a
  | 1 => coneInProof_2 n fun _ => lo
  | 2 => coneInProof_2 n fun _ => hi

def artinLSeries_38 (σ : ℝ≥0) (c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • c
  | 1 => 0
  | 2 => 0

def minToNNReal (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • (a - c)
  | 1 => fun _ μ => min lo μ.toNNReal
  | 2 => fun _ μ => min hi μ.toNNReal

def coneRange_2 (p n : ℕ) [Fact p.Prime] (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℝ
  | 0 => σ * (cardEqT p n a a + cardEqT p n c c)
  | 1 => lo * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n a
  | 2 => hi * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n c + ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p

theorem measurableSetInProof : MeasurableSet (windowRange p) := by
  unfold windowRange
  exact measurableSet_Ioo

theorem integrableGtGaussianReal {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (hFMemIntermediateField : ∀ μ, f μ ≤ F) (hDerivativeIdentity_2 : ∀ μ, g μ ≤ G) : Integrable (fun μ => (f μ : ℝ) * g μ) (logMeasure p) := by
  haveI := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable ((F : ℝ) * G)
    (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hFMemIntermediateField μ) (by exact_mod_cast hDerivativeIdentity_2 μ) (by positivity) (by positivity)

theorem integrableGtVolume {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (hFMemIntermediateField : ∀ μ, f μ ≤ F) (hDerivativeIdentity_2 : ∀ μ, g μ ≤ G) :
    Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p g μ) (logMeasure p) :=
  integrableGtGaussianReal (hf.indicator measurableSetInProof) (hg.indicator measurableSetInProof)
    (fun μ => (Set.indicator_le_self _ _ μ).trans (hFMemIntermediateField μ)) (fun μ => (Set.indicator_le_self _ _ μ).trans (hDerivativeIdentity_2 μ))

theorem measurePrimeLeLog_3 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0} (hFMemIntermediateField : ∀ μ, f μ ≤ F)
    (hDerivativeIdentity_2 : ∀ μ, g μ ≤ G) {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h : ∀ μ, (f μ : ℝ) * g μ ≤ (Set.Icc lo hi).indicator (fun _ => K) μ) :
    weightInner p f g ≤ K * Real.log (hi / lo) := by
  haveI := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  unfold weightInner
  have hint : Integrable (fun μ => (Set.Icc lo hi).indicator (fun _ => K) μ) (logMeasure p) :=
    (integrable_const K).indicator measurableSet_Icc
  calc ∫ μ, (f μ : ℝ) * g μ ∂logMeasure p ≤ ∫ μ, (Set.Icc lo hi).indicator (fun _ => K) μ ∂logMeasure p :=
        integral_mono (integrableGtGaussianReal hf hg hFMemIntermediateField hDerivativeIdentity_2) hint fun μ => h μ
    _ = (logMeasure p).real (Set.Icc lo hi) * K := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (hi / lo) * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hlo).2 hlh))
          (ZeroFreeHalfPlane.HcposHceilTheory.measureLeENNReal p hlo hlh)
    _ = K * Real.log (hi / lo) := mul_comm _ _

theorem logLeOne_8 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ 19 / 10 * lo) :
    Real.log (hi / lo) ≤ 1 := by
  have hpos : 0 < hi / lo := div_pos (hlo.trans_le hlh) hlo
  have h2 : hi / lo ≤ 2 := by
    rw [div_le_iff₀ hlo]
    linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem integrableGtMeasure_9 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ μ, |f μ| ≤ C) : Integrable f (logMeasure p) := by
  haveI := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun μ => by
    rw [Real.norm_eq_abs]; exact h μ)

theorem measurePrimeBound {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K)
    (hg1 : ∀ μ, g μ ≤ 1) {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hgs : ∀ μ, g μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) ≤ K := by
  have hLoNonneg_2 : (0 : ℝ) < lo := by have : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
                                        linarith
  have hToNNRealEqToNNRealLeToNNReal : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  have hcf : ∀ μ, ZeroFreeHalfPlane.aevalEqRange p f μ ≤ K := fun μ => (Set.indicator_le_self _ _ μ).trans (hfK μ)
  have hcg : ∀ μ, ZeroFreeHalfPlane.aevalEqRange p g μ ≤ 1 := fun μ => (Set.indicator_le_self _ _ μ).trans (hg1 μ)
  have h := measurePrimeLeLog_3 (p := p) (hf.indicator measurableSetInProof) (hg.indicator measurableSetInProof) hcf hcg
    (K := K) K.2 hLoNonneg_2 hToNNRealEqToNNRealLeToNNReal (fun μ => by
      show (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p g μ ≤ _
      by_cases h0 : g μ = 0
      · have : ZeroFreeHalfPlane.aevalEqRange p g μ = 0 := by
          unfold ZeroFreeHalfPlane.aevalEqRange
          by_cases hμ : μ ∈ windowRange p
          · rw [Set.indicator_of_mem hμ, h0]
          · rw [Set.indicator_of_notMem hμ]
        rw [this, NNReal.coe_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => K.2) μ
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from hgs μ h0)]
        have e1 : (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) ≤ K := by exact_mod_cast hcf μ
        have e2 : (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) ≤ 1 := by exact_mod_cast hcg μ
        calc (ZeroFreeHalfPlane.aevalEqRange p f μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p g μ ≤ K * 1 :=
              mul_le_mul e1 e2 (by positivity) K.2
          _ = K := mul_one _)
  have hl := logLeOne_8 hLoNonneg_2 hToNNRealEqToNNRealLeToNNReal hhi
  calc weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) ≤ K * Real.log (hi / lo) := h
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hl K.2
    _ = K := mul_one _

section Pair

variable (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hac : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)

include ha hc hac in
theorem measurePrimeIdentity_45 (σ : ℝ≥0) (m : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((σ • a + σ • c) m)) (ZeroFreeHalfPlane.aevalEqRange p (c m)) +
            weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((σ • c) m + (σ • (a - c)) m)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) =
      σ * (weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m)) (ZeroFreeHalfPlane.aevalEqRange p (a m)) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c m)) (ZeroFreeHalfPlane.aevalEqRange p (c m))) := by
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  have measureInProof_2 := ha.1 m
  have matrixInProof_8 := hc.1 m
  have b1Impl : ∀ μ, (σ • a + σ • c) m μ ≤ σ * MatrixFrameConeData + σ * Bc := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hOneLePow m μ) zero_le) (mul_le_mul_of_nonneg_left (hBc m μ) zero_le)
  have b2Impl : ∀ μ, ((σ • c) m + (σ • (a - c)) m) μ ≤ σ * Bc + σ * MatrixFrameConeData := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hBc m μ) zero_le) (mul_le_mul_of_nonneg_left (tsub_le_self.trans (hOneLePow m μ)) zero_le)
  have i1Impl : Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p ((σ • a + σ • c) m) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (c m) μ) (logMeasure p) :=
    integrableGtVolume (p := p) ((measureInProof_2.const_smul σ).add (matrixInProof_8.const_smul σ)) matrixInProof_8 b1Impl (hBc m)
  have i2Impl : Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p ((σ • c) m + (σ • (a - c)) m) μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (a m - c m) μ)
      (logMeasure p) :=
    integrableGtVolume (p := p) ((matrixInProof_8.const_smul σ).add ((measureInProof_2.sub matrixInProof_8).const_smul σ)) (measureInProof_2.sub matrixInProof_8) b2Impl
    (fun μ => tsub_le_self.trans (hOneLePow m μ))
  have i3Impl := integrableGtVolume (p := p) measureInProof_2 measureInProof_2 (hOneLePow m) (hOneLePow m)
  have i4Impl := integrableGtVolume (p := p) matrixInProof_8 matrixInProof_8 (hBc m) (hBc m)
  unfold weightInner
  rw [← integral_add i1Impl i2Impl, ← integral_add i3Impl i4Impl, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · have hca := (hac m μ hμ).1
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hca]
    ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem measurePrimeIdentity_46 {lo : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ) (m : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun _ => lo)) (ZeroFreeHalfPlane.aevalEqRange p (c m)) +
            weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min lo μ.toNNReal)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) =
      lo * weightMass p (ZeroFreeHalfPlane.aevalEqRange p (a m)) := by
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  have measureInProof_2 := ha.1 m
  have matrixInProof_8 := hc.1 m
  have i1Impl := integrableGtVolume (p := p) (measurable_const (a := lo)) matrixInProof_8 (fun _ => le_rfl) (hBc m)
  have i2Impl := integrableGtVolume (p := p) (measurable_const.min measurable_real_toNNReal) (measureInProof_2.sub matrixInProof_8)
    (fun μ => min_le_left lo μ.toNNReal) (fun μ => tsub_le_self.trans (hOneLePow m μ))
  unfold weightInner weightMass
  rw [← integral_add i1Impl i2Impl, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · have hca := (hac m μ hμ).1
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := le_trans lo.2 h1
      have hminImpl : min lo μ.toNNReal = lo := min_eq_left ((Real.le_toNNReal_iff_coe_le hμ0).2 h1)
      rw [hminImpl, NNReal.coe_sub hca]
      ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem measurePrimeIdentity_50 {hi : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → μ ≤ hi) (m : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun _ => hi)) (ZeroFreeHalfPlane.aevalEqRange p (c m)) +
            weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min hi μ.toNNReal)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) =
      hi * weightMass p (ZeroFreeHalfPlane.aevalEqRange p (c m)) + ∫ μ in windowRange p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p := by
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  have measureInProof_2 := ha.1 m
  have matrixInProof_8 := hc.1 m
  have i1Impl := integrableGtVolume (p := p) (measurable_const (a := hi)) matrixInProof_8 (fun _ => le_rfl) (hBc m)
  have i2Impl := integrableGtVolume (p := p) (measurable_const.min measurable_real_toNNReal) (measureInProof_2.sub matrixInProof_8)
    (fun μ => min_le_left hi μ.toNNReal) (fun μ => tsub_le_self.trans (hOneLePow m μ))
  have i3Impl : Integrable (fun μ => (hi : ℝ) * ZeroFreeHalfPlane.aevalEqRange p (c m) μ) (logMeasure p) :=
    (integrableGtMeasure_9 (matrixInProof_8.indicator measurableSetInProof).coe_nnreal_real Bc fun μ => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast (Set.indicator_le_self _ _ μ).trans (hBc m μ)).const_mul _
  have i4Impl : Integrable ((windowRange p).indicator fun μ => ((a m μ : ℝ) - c m μ) * μ) (logMeasure p) := by
    refine integrableGtMeasure_9 ((((measureInProof_2.coe_nnreal_real).sub matrixInProof_8.coe_nnreal_real).mul measurable_id).indicator
      measurableSetInProof) ((MatrixFrameConeData + Bc) * p) fun μ => ?_
    by_cases hμ : μ ∈ windowRange p
    · rw [Set.indicator_of_mem hμ, abs_mul]
      have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold windowRange at h
        exact h
      have e1 : |(a m μ : ℝ) - c m μ| ≤ MatrixFrameConeData + Bc := by
        rw [abs_le]
        have := hOneLePow m μ
        have := hBc m μ
        constructor <;> push_cast <;> nlinarith [NNReal.coe_nonneg (a m μ), NNReal.coe_nonneg (c m μ),
          (show (a m μ : ℝ) ≤ MatrixFrameConeData by exact_mod_cast hOneLePow m μ), (show (c m μ : ℝ) ≤ Bc by exact_mod_cast hBc m μ)]
      have e2 : |μ| ≤ p := by
        rw [abs_of_pos (by linarith [hμ'.1])]
        linarith [hμ'.2]
      exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  rw [← integral_indicator measurableSetInProof]
  unfold weightInner weightMass
  rw [← integral_add i1Impl i2Impl, ← integral_const_mul, ← integral_add i3Impl i4Impl]
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · have hca := (hac m μ hμ).1
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold windowRange at h
        exact h
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
      have hminImpl : min hi μ.toNNReal = μ.toNNReal := min_eq_right ((Real.toNNReal_le_iff_le_coe).2 h1)
      rw [hminImpl, NNReal.coe_sub hca, Real.coe_toNNReal _ hμ0]
      ring
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

end Pair

section Clause

variable (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hac : ∀ m, ∀ μ ∈ windowRange p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
  (ha1Impl : ∀ m μ, a m μ ≤ 1) {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
  (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)

include ha hc ha1Impl hlo hlh hhi hsupp in
theorem measurePrimeLeElim {f : ℝ → ℝ≥0} (hf : Measurable f) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K) (m : ℕ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) ≤ K :=
  measurePrimeBound (p := p) hf ((ha.1 m).sub (hc.1 m)) hfK (fun μ => tsub_le_self.trans (ha1Impl m μ)) hlo hlh hhi
    (fun μ h => hsupp m μ fun h0 => h (by show a m μ - c m μ = 0; rw [h0, zero_tsub]))

include ha hc ha1Impl hlo hlh hhi hsupp in
theorem subLeN : cardEqT p n (a - c) (a - c) ≤ n := by
  unfold cardEqT
  calc ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((a - c) i)) (ZeroFreeHalfPlane.aevalEqRange p ((a - c) i))
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := measurePrimeLeElim (p := p) ha hc ha1Impl hlo hlh hhi hsupp ((ha.1 i).sub (hc.1 i)) (K := 1)
            (fun μ => tsub_le_self.trans (ha1Impl i μ)) i
          rw [NNReal.coe_one] at h
          exact h
    _ = n := by simp

include ha hc in
theorem measurableInProof_14 (j : Fin 3) (m : ℕ) : Measurable (minToNNReal σ lo hi a c j m) := by
  fin_cases j
  · exact ((ha.1 m).sub (hc.1 m)).const_smul σ
  · exact measurable_const.min measurable_real_toNNReal
  · exact measurable_const.min measurable_real_toNNReal

include ha1Impl hσ hlh in
theorem midBound (j : Fin 3) (m : ℕ) (μ : ℝ) : minToNNReal σ lo hi a c j m μ ≤ hi := by
  fin_cases j
  · show σ * (a m μ - c m μ) ≤ hi
    exact (mul_le_of_le_one_right zero_le (tsub_le_self.trans (ha1Impl m μ))).trans (hσ.trans hlh)
  · exact (min_le_left _ _).trans hlh
  · exact min_le_left _ _

include ha hc ha1Impl hσ hlo hlh hhi hsupp in
theorem rangeLeMul_12 (j : Fin 3) :
    ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (minToNNReal σ lo hi a c j m)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) ≤ n * hi := by
  calc ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (minToNNReal σ lo hi a c j m)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m))
        ≤ ∑ _m ∈ Finset.range n, (hi : ℝ) := Finset.sum_le_sum fun m _ =>
          measurePrimeLeElim (p := p) ha hc ha1Impl hlo hlh hhi hsupp (measurableInProof_14 ha hc j m) (midBound ha1Impl hσ hlh j m) m
    _ = n * hi := by simp

include ha hc hac hsupp in
theorem rangeEqConeRange (j : Fin 3) :
    cardEqT p n (coneInProof_21 n σ lo hi a j + artinLSeries_38 σ c j) c +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (artinLSeries_38 σ c j m + minToNNReal σ lo hi a c j m)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) =
      coneRange_2 p n σ lo hi a c j := by
  fin_cases j
  · show cardEqT p n (σ • a + σ • c) c +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((σ • c) m + (σ • (a - c)) m)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) =
      σ * (cardEqT p n a a + cardEqT p n c c)
    unfold cardEqT
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => measurePrimeIdentity_45 ha hc hac σ m
  · show cardEqT p n (coneInProof_2 n (fun _ => lo) + 0) c +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m))
          (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) = lo * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n a
    unfold cardEqT ZeroFreeHalfPlane.Cone.eNNRealLeMetric
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (coneInProof_2 n (fun _ => lo) + 0) m = fun _ => lo := by
      funext μ
      simp [coneInProof_2, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m = fun μ : ℝ => min lo μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact measurePrimeIdentity_46 ha hc hac (fun m μ h => (hsupp m μ h).1) m
  · show cardEqT p n (coneInProof_2 n (fun _ => hi) + 0) c +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m))
          (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) =
      hi * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n c + ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p
    unfold cardEqT ZeroFreeHalfPlane.Cone.eNNRealLeMetric
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (coneInProof_2 n (fun _ => hi) + 0) m = fun _ => hi := by
      funext μ
      simp [coneInProof_2, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m = fun μ : ℝ => min hi μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact measurePrimeIdentity_50 ha hc hac (fun m μ h => (hsupp m μ h).2) m

include ha hc hac ha1Impl hσ hlo hlh hhi hsupp in
theorem coneRangeLeRange (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    coneRange_2 p n σ lo hi a c j - ε * (n * hi) ≤
      cardEqT p n (coneInProof_21 n σ lo hi a j + artinLSeries_38 σ c j) c +
        ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (artinLSeries_38 σ c j m + minToNNReal σ lo hi a c j m)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) -
        ε * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (minToNNReal σ lo hi a c j m)) (ZeroFreeHalfPlane.aevalEqRange p (a m - c m)) := by
  rw [rangeEqConeRange ha hc hac hsupp j]
  linarith [mul_le_mul_of_nonneg_left (rangeLeMul_12 ha hc ha1Impl hσ hlo hlh hhi hsupp (p := p) j) hε]

end Clause

end ArtinLSeries.BoxTileEstimates.ClauseZeroTsubTheory
