module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamLamData
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle
public import P.PrimeDigitModels.WeightApproximation.SubmoduleMatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.CoeNnrealRealOfBoundTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime]

theorem ofApplyIdentity_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (c : ℝ≥0) : MeasurableCondition n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem monotoneOfApply {i n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition i a) (h : i ≤ n) : MeasurableCondition n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem measureEqLog : (logMeasure p).real Set.univ = Real.log p := by
  have h2 : (Measure.map Real.log (logMeasure p)) Set.univ = (logMeasure p) Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  rw [DisjointLeftFactTheory.measureEqVolume, Measure.restrict_apply_univ, Real.volume_Ico, zero_add, sub_zero] at h2
  rw [measureReal_def, ← h2,
    ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

theorem measurePrimeLeLog {f g : ℝ → ℝ≥0} {F G : ℝ} (hf : ∀ μ, (f μ : ℝ) ≤ F) (hg : ∀ μ, (g μ : ℝ) ≤ G)
    (hF : 0 ≤ F) : weightInner p f g ≤ F * G * Real.log p := by
  have := SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  have h := norm_integral_le_of_norm_le_const (μ := logMeasure p) (f := fun μ => (f μ : ℝ) * g μ) (C := F * G)
    (Filter.Eventually.of_forall fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hf μ) (hg μ) (by positivity) hF)
  rw [measureEqLog, Real.norm_eq_abs] at h
  unfold weightInner
  exact (le_abs_self _).trans h

theorem rangeLeLog_7 {n : ℕ} {f g : ℕ → ℝ → ℝ≥0} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ m, ∀ μ ∈ windowRange p, (f m μ : ℝ) ≤ F) (hg : ∀ m, ∀ μ ∈ windowRange p, (g m μ : ℝ) ≤ G) :
    ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f m)) (ZeroFreeHalfPlane.aevalEqRange p (g m)) ≤ n * (F * G * Real.log p) := by
  have hc : ∀ (u : ℕ → ℝ → ℝ≥0) (U : ℝ), 0 ≤ U → (∀ m, ∀ μ ∈ windowRange p, (u m μ : ℝ) ≤ U) →
      ∀ m μ, (ZeroFreeHalfPlane.aevalEqRange p (u m) μ : ℝ) ≤ U := by
    intro u U hU hu m μ
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact hu m μ hμ
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero]; exact hU
  calc _ ≤ ∑ m ∈ Finset.range n, F * G * Real.log p :=
        Finset.sum_le_sum fun m _ => measurePrimeLeLog (hc f F hF hf m) (hc g G hG hg m) hF
    _ = n * (F * G * Real.log p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem measurePrimeIdentity_8 (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (c • f)) g = c * weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) g := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1; funext μ
  by_cases hμ : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, hμ, mul_assoc]

theorem addIdentity_147 (n : ℕ) (c : ℝ≥0) (a b C : ℕ → ℝ → ℝ≥0) :
    cardEqT p n (c • a + c • b) C = c * cardEqT p n (fun i μ => a i μ + b i μ) C := by
  unfold cardEqT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c • a + c • b) i = c • fun μ => a i μ + b i μ := by funext μ; simp [mul_add]
  rw [this, measurePrimeIdentity_8]

theorem measurePrimeIdentity_5 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (coneInProof_47 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f + g)) (ZeroFreeHalfPlane.aevalEqRange p h) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p h) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (ZeroFreeHalfPlane.aevalEqRange p h) := by
  have := SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure (p := p)
  obtain ⟨mvPolynomialInProof_1023, coeffInProof_57⟩ := coneInProof_47
  have hI : ∀ u : ℝ → ℝ≥0, Measurable u → (∃ B : ℝ≥0, ∀ μ, u μ ≤ B) →
      Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p u μ : ℝ) * ZeroFreeHalfPlane.aevalEqRange p h μ) (logMeasure p) := by
    rintro u hu ⟨B, hB⟩
    refine Integrable.of_bound (((hu.indicator measurableSetInProof).coe_nnreal_real).mul
      ((hh.indicator measurableSetInProof).coe_nnreal_real)).aestronglyMeasurable ((B : ℝ) * mvPolynomialInProof_1023)
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (hB μ)))
      (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (coeffInProof_57 μ))) (by positivity) (by positivity)
  unfold weightInner
  rw [← integral_add (hI f hf hfb) (hI g hg hgb)]
  congr 1; funext μ
  by_cases hμ : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, hμ, add_mul]

theorem measurePrimeIdentity_6 {f f' g : ℝ → ℝ≥0} (h : ∀ μ ∈ windowRange p, f μ * g μ = f' μ * g μ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p g) = weightInner p (ZeroFreeHalfPlane.aevalEqRange p f') (ZeroFreeHalfPlane.aevalEqRange p g) := by
  unfold weightInner; congr 1; funext μ
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]

theorem measurePrimeEqMeasure_2 (hw : IooCondition) {f g : ℝ → ℝ≥0} (hfg : ∀ μ ∈ windowRange p, g μ ≤ f μ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p (fun μ => f μ - g μ)) (ZeroFreeHalfPlane.aevalEqRange p toNNRealInProof_15) = ∫ μ in windowRange p, ((f μ : ℝ) - g μ) * μ ∂logMeasure p := by
  unfold weightInner
  rw [← integral_indicator measurableSetInProof]
  congr 1; funext μ
  by_cases hμ : μ ∈ windowRange p
  · have h1 := (oneStrictBound hw hμ).1
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, toNNRealInProof_15, NNReal.coe_sub (hfg μ hμ),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
  · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]

theorem matrixIsUnitIffIsUnitDet {n : ℕ} {E₁ E₂ L L' : MixedSampleSpace → ZMod (p ^ n)} {v : OnePoint (ZMod p)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (hF : MatrixCondition_2 E₁ E₂ v L L') : IsUniformLocal (pairVariables L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact LevelLift.zModGt_6 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

theorem computableGt_18 {n : ℕ} {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) : IsUniformLocal L := h.computableGt

theorem indicatorLeSelf {n : ℕ} {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) : IsUniformLocal L' := h.snd

theorem finsuppWeightApplyEq {W : ResidueGaussianGeometry p} {N : Finset (OnePoint (ZMod p))} {z z' : OnePoint (PrimeFieldClosure p) → W.M.F} {ξ : MonotoneCharZeroCondition p W.M}
    (h : ∀ v ∈ N, z (onePointEmbedding (K := PrimeFieldClosure p) p v) = z' (onePointEmbedding (K := PrimeFieldClosure p) p v)) :
    submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) z ξ = submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) z' ξ := by
  unfold submonoidEnd.TotalDegreeTopCondition
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_congr rfl fun v hvImpl => by rw [h v hvImpl]]

end ZeroFreeHalfPlane.CoeNnrealRealOfBoundTheory
