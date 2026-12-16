module
public import P.LogMeasureWeights.ConePointAverages.CardGam
public import P.PrimeDigitModels.FibRadiusFormulas.ExpandLtMemNhds
public import P.LogMeasureWeights.ConePointAverages.SubLeSum
public import P.PrimeDigitModels.WeightApproximation.HUIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.Cone.AbsMaxSubMaxLeAbsToNNRealEqZeroTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem measurableSetInProof_8 : MeasurableSet (windowRange p) := by
  unfold ArithmeticProofFramework.PrimePowerModules.windowRange
  exact measurableSet_Ioo

theorem nNRealCoeSubDef_2 (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((x' : ℝ) - x), neg_abs_le ((x' : ℝ) - x), le_abs_self ((y' : ℝ) - y),
    neg_abs_le ((y' : ℝ) - y)]

theorem powLeMul_3 {x x' e s : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : |x' - x| ≤ e) (hs : x' + x ≤ s) :
    |x' ^ 2 - x ^ 2| ≤ e * s := by
  rw [show x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) by ring, abs_mul, abs_of_nonneg (add_nonneg hx' hx)]
  exact mul_le_mul he hs (add_nonneg hx' hx) ((abs_nonneg _).trans he)

theorem sumLeCard_5 {f : OnePoint (ZMod p) → ℝ} {C : ℝ} (h : ∀ v ∈ N, f v ≤ C) :
    ∑ v ∈ N, f v ≤ N.card * C := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem continuousOnePoint (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => onePointZMod_7 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  refine (subLeSum N ω ω').trans ?_
  calc ∑ v ∈ N, |(ω v : ℝ) - ω' v| ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem measurableGtCone_2 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ} (hd : ∀ v, Measurable (d v m)) :
    Measurable (toNNRealInProof_5 N d m) := by
  unfold toNNRealInProof_5
  exact measurable_real_toNNReal.mul ((continuousOnePoint N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hd v).div measurable_real_toNNReal))

theorem sumBound_78 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (toNNRealInProof_5 N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold toNNRealInProof_5
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, NNReal.coe_zero]
    exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (sumBound_6 N fun v => d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    refine (mul_le_mul_of_nonneg_left h hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by field_simp

theorem unfoldLeOrGt (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(toNNRealInProof_5 N d' m μ : ℝ) - toNNRealInProof_5 N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold toNNRealInProof_5
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, zero_mul, sub_self, abs_zero]
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left (subLeSum N _ _) hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [NNReal.coe_div, hμ']
    rw [← sub_div, abs_div, abs_of_pos hμ]
    field_simp

theorem sumIdentity_424 (m : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    (coneInProof_8 N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + toNNRealMin N (a - c) m μ) / 2 := by
  simp only [coneInProof_8, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
  push_cast
  ring

theorem maxIdentity_46 (m : ℕ) {μ : ℝ} (hμ : μ ∈ windowRange p) :
    (coneInProof_7 N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - toNNRealMin N (a - c) m μ) 0 / 2 := by
  simp only [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sum,
    NNReal.coe_add]
  norm_num

theorem integrableOnGtIoc {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ windowRange p, |f μ| ≤ C) :
    IntegrableOn f (windowRange p) (logMeasure p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSetInProof_8 fun μ hμ => by rw [Real.norm_eq_abs]; exact hC μ hμ)

theorem sumBound_24 (ha : ∀ v, MeasurableCondition n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose MatrixFrameConeData hOneLePow using fun v => (ha v).2.1
  exact ⟨∑ v ∈ N, (MatrixFrameConeData v : ℝ), Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _,
    fun m μ => Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (hOneLePow v m μ)⟩

theorem sumBound_117 (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (by simp only [Pi.sub_apply]; exact tsub_le_self)

theorem integrableOnGtMeasure (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v)) (m : ℕ) :
    IntegrableOn (fun μ => (toNNRealInProof_5 N (a - c) m μ : ℝ) ^ 2 - (toNNRealMin N (a - c) m μ : ℝ) ^ 2) (windowRange p) (logMeasure p) := by
  obtain ⟨B, -, hB⟩ := sumBound_24 (N := N) ha
  have hd : ∀ v, Measurable ((a - c) v m) := fun v => ((ha v).1 m).sub ((hc v).1 m)
  refine integrableOnGtIoc (((measurableGtCone_2 hd).coe_nnreal_real.pow_const 2).sub
    ((measurableGtCone ha hc m).coe_nnreal_real.pow_const 2)) (B ^ 2) fun μ hμ => ?_
  have h0 := valuePos_33 hμ
  have hs := (sumBound_78 (N := N) (a - c) m μ).trans ((sumBound_117 m μ).trans (hB m μ))
  have hi := (sumBound_16 (N := N) (a - c) m h0.le).trans ((sumBound_117 m μ).trans (hB m μ))
  have hs0 := NNReal.coe_nonneg (toNNRealInProof_5 N (a - c) m μ)
  have hi0Impl := NNReal.coe_nonneg (toNNRealMin N (a - c) m μ)
  rw [abs_le]
  constructor <;> nlinarith

theorem powBoundInProof_873 {x k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : |x| ≤ k * (2 * δ)) :
    x ^ 2 ≤ 4 * k ^ 2 * δ := by
  have h0 := abs_nonneg x
  have hx := sq_abs x
  have h2 : |x| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]

theorem coneLeLog {X X' : ℕ → ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ∀ μ ∈ windowRange p, ((X' m μ : ℝ) - X m μ) ^ 2 ≤ C) :
    finrankZMod p n X' X ≤ n * (C * (logMeasure p).real Set.univ) := by
  unfold finrankZMod
  refine (Finset.sum_le_sum fun m _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  unfold hasSumGtSum
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    exact h m μ hμ
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, hC]

theorem measurePrimeEqMeasure (f : ℝ → ℝ≥0) : weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p f) = ∫ μ in windowRange p, (f μ : ℝ) ^ 2 ∂logMeasure p := by
  unfold weightInner ZeroFreeHalfPlane.aevalEqRange
  rw [← integral_indicator measurableSetInProof_8]
  congr 1
  funext μ
  by_cases h : μ ∈ windowRange p
  · simp [Set.indicator_of_mem h, pow_two]
  · simp [Set.indicator_of_notMem h]

theorem addBound_96 (hW : IooCondition) (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, MeasurableCondition n (a' v)) →
      (∀ v, MeasurableCondition n (c' v)) → (∀ v i, ∀ μ ∈ windowRange p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ windowRange p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |rangeToNNReal p n N a' c' - rangeToNNReal p n N a c| ≤ K * δ ∧
        finrankZMod p n (coneInProof_8 N a' c') (coneInProof_8 N a c) ≤ K * δ ∧ finrankZMod p n (coneInProof_7 N a' c') (coneInProof_7 N a c) ≤ K * δ := by
  obtain ⟨BsImpl, hValueNonneg_72, hBs⟩ := sumBound_24 (N := N) ha
  have hk : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMr : 0 ≤ ((logMeasure p).restrict (windowRange p)).real Set.univ := measureReal_nonneg
  have hM : 0 ≤ (logMeasure p).real Set.univ := measureReal_nonneg
  refine ⟨2 * n * N.card * (2 * BsImpl + N.card) * ((logMeasure p).restrict (windowRange p)).real Set.univ +
    4 * n * (N.card : ℝ) ^ 2 * (logMeasure p).real Set.univ, ?_⟩
  intro δ hδ hδ1 a' c' ha' hc' _ valuationAlgebraMap_5
  have hK1 : 0 ≤ 2 * n * N.card * (2 * BsImpl + N.card) * ((logMeasure p).restrict (windowRange p)).real Set.univ := by positivity
  have hK2 : 0 ≤ 4 * n * (N.card : ℝ) ^ 2 * (logMeasure p).real Set.univ := by positivity
  have hsub : ∀ (f g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) v m μ, (f - g) v m μ = f v m μ - g v m μ :=
    fun _ _ _ _ _ => rfl
  have hdd : ∀ m, ∀ μ ∈ windowRange p, ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => sumLeCard_5 fun v _ => by
      obtain ⟨h1, h2⟩ := valuationAlgebraMap_5 v m μ hμ
      rw [hsub, hsub]
      refine (nNRealCoeSubDef_2 _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith
  have hSd : ∀ m, ∀ μ ∈ windowRange p, |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤
      N.card * (2 * δ) := fun m μ hμ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sumLeCard_5 fun v _ => ?_)
    obtain ⟨h1, h2⟩ := valuationAlgebraMap_5 v m μ hμ
    have h1Impl := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h1Impl.1, h1Impl.2, h2'.1, h2'.2]
  have differentiableAtInProof_33 : ∀ m, ∀ μ ∈ windowRange p, |(toNNRealMin N (a' - c') m μ : ℝ) - toNNRealMin N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (coeToNNRealAbsMaxSubMaxLeAbs_2 _ _ m m μ).trans (hdd m μ hμ)
  have hCardIdentity_81 : ∀ m, ∀ μ ∈ windowRange p, |(toNNRealInProof_5 N (a' - c') m μ : ℝ) - toNNRealInProof_5 N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (unfoldLeOrGt _ _ m μ).trans (hdd m μ hμ)
  have hCardIdentity_84 : ∀ m, ∀ μ ∈ windowRange p, ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ BsImpl + N.card := fun m μ hμ => by
    refine (sumBound_117 m μ).trans ?_
    have h : ∑ v ∈ N, (a' v m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + 1) := Finset.sum_le_sum fun v _ => by
      have := abs_le.mp (valuationAlgebraMap_5 v m μ hμ).1
      linarith [this.1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith [hBs m μ]
  have hF : ∀ m, ∀ μ ∈ windowRange p, |((toNNRealInProof_5 N (a' - c') m μ : ℝ) ^ 2 - (toNNRealMin N (a' - c') m μ : ℝ) ^ 2) -
      ((toNNRealInProof_5 N (a - c) m μ : ℝ) ^ 2 - (toNNRealMin N (a - c) m μ : ℝ) ^ 2)| ≤
      2 * (N.card * (2 * δ) * (2 * BsImpl + N.card)) := fun m μ hμ => by
    have h0 := (valuePos_33 hμ).le
    have hdB := (sumBound_117 (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
    have e1 := powLeMul_3 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (hCardIdentity_81 m μ hμ)
      (add_le_add ((sumBound_78 _ m μ).trans (hCardIdentity_84 m μ hμ)) ((sumBound_78 _ m μ).trans hdB))
    have e2 := powLeMul_3 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (differentiableAtInProof_33 m μ hμ)
      (add_le_add ((sumBound_16 _ m h0).trans (hCardIdentity_84 m μ hμ)) ((sumBound_16 _ m h0).trans hdB))
    have e1' := abs_le.mp e1
    have e2' := abs_le.mp e2
    rw [abs_le]
    constructor <;> nlinarith [e1'.1, e1'.2, e2'.1, e2'.2]
  refine ⟨?_, ?_, ?_⟩
  · unfold rangeToNNReal
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm : ∀ m ∈ Finset.range n,
        |(∫ μ in windowRange p, ((toNNRealInProof_5 N (a' - c') m μ : ℝ) ^ 2 - (toNNRealMin N (a' - c') m μ : ℝ) ^ 2) ∂logMeasure p) -
          ∫ μ in windowRange p, ((toNNRealInProof_5 N (a - c) m μ : ℝ) ^ 2 - (toNNRealMin N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p| ≤
        2 * (N.card * (2 * δ) * (2 * BsImpl + N.card)) * ((logMeasure p).restrict (windowRange p)).real Set.univ := fun m _ => by
      rw [← integral_sub (integrableOnGtMeasure ha' hc' m) (integrableOnGtMeasure ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem measurableSetInProof_8
        fun μ hμ => by rw [Real.norm_eq_abs]; exact hF m μ hμ)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    nlinarith [mul_nonneg hK2 hδ.le]
  · refine (coneLeLog (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      powBoundInProof_873 hk hδ hδ1 ?_).trans ?_
    · rw [sumIdentity_424 m hμ, sumIdentity_424 m hμ]
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (differentiableAtInProof_33 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]
  · refine (coneLeLog (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      powBoundInProof_873 hk hδ hδ1 ?_).trans ?_
    · rw [maxIdentity_46 m hμ, maxIdentity_46 m hμ, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (differentiableAtInProof_33 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]

theorem addEqRange_2 (hW : IooCondition) (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hac : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    cardEqT p n (coneInProof_8 N a c) (coneInProof_8 N a c) + cardEqT p n (coneInProof_7 N a c) (coneInProof_7 N a c) + rangeToNNReal p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (toNNRealInProof_5 N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p := by
  obtain ⟨MatrixFrameConeData, -, hOneLePow⟩ := sumBound_24 (N := N) ha
  obtain ⟨Bc, -, hBc⟩ := sumBound_24 (N := N) hc
  have hS : ∀ m μ, ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) ≤ MatrixFrameConeData + Bc := fun m μ => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (hOneLePow m μ) (hBc m μ)
  have hG : ∀ m, ∀ μ ∈ windowRange p, (toNNRealMin N (a - c) m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := fun m μ hμ => by
    have := NNReal.coe_le_coe.mpr (subLeSum_4 (N := N) (a := a) (c := c) m (valuePos_33 hμ).le)
    simp only [NNReal.coe_sum, NNReal.coe_add] at this
    exact this
  have hC : ∀ m, ∀ μ ∈ windowRange p, (coneInProof_7 N a c m μ : ℝ) =
      ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - toNNRealMin N (a - c) m μ) / 2 := fun m μ hμ => by
    rw [maxIdentity_46 m hμ, max_eq_left (sub_nonneg.mpr (hG m μ hμ))]
  have hmSImpl : ∀ m, Measurable fun μ => ∑ v ∈ N, (a v m μ + c v m μ) := fun m =>
    Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)
  have hmAImpl : ∀ m, Measurable (coneInProof_8 N a c m) := fun m => by
    simp only [coneInProof_8, ZeroFreeHalfPlane.aevalEqRange]
    exact (((hmSImpl m).add (measurableGtCone ha hc m)).div_const 2).indicator measurableSetInProof_8
  have hmC : ∀ m, Measurable (coneInProof_7 N a c m) := fun m => by
    simp only [coneInProof_7, ZeroFreeHalfPlane.aevalEqRange]
    exact (((hmSImpl m).sub (measurableGtCone ha hc m)).div_const 2).indicator measurableSetInProof_8
  have hIABound : ∀ m, IntegrableOn (fun μ => (coneInProof_8 N a c m μ : ℝ) ^ 2) (windowRange p) (logMeasure p) := fun m =>
    integrableOnGtIoc ((hmAImpl m).coe_nnreal_real.pow_const 2) ((MatrixFrameConeData + Bc) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), sumIdentity_424 m hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (toNNRealMin N (a - c) m μ)
      nlinarith
  have elimCond_2 : ∀ m, IntegrableOn (fun μ => (coneInProof_7 N a c m μ : ℝ) ^ 2) (windowRange p) (logMeasure p) := fun m =>
    integrableOnGtIoc ((hmC m).coe_nnreal_real.pow_const 2) ((MatrixFrameConeData + Bc) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), hC m μ hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (toNNRealMin N (a - c) m μ)
      nlinarith
  simp only [cardEqT, rangeToNNReal, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hAC : IntegrableOn (fun μ => (coneInProof_8 N a c m μ : ℝ) ^ 2 + (coneInProof_7 N a c m μ : ℝ) ^ 2) (windowRange p) (logMeasure p) :=
    (hIABound m).add (elimCond_2 m)
  rw [measurePrimeEqMeasure, measurePrimeEqMeasure, ← integral_const_mul, ← integral_add (hIABound m) (elimCond_2 m),
    ← integral_add hAC ((integrableOnGtMeasure ha hc m).const_mul _)]
  refine setIntegral_congr_fun measurableSetInProof_8 fun μ hμ => ?_
  rw [sumIdentity_424 m hμ, hC m μ hμ]
  ring

end ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory
