module
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.ConePointAverages.RangeFilter
public import P.LogMeasureWeights.ConePointAverages.MeasurableConditionIdentity
public import P.LogMeasureWeights.ConePointAverages.MeasurableSetEqIcc
public import P.LogMeasureWeights.ConePointAverages.GamLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.PrimeDigitModels.WeightApproximation.HUIoo
public import P.PrimeDigitModels.WeightApproximation.SubmoduleMatrixCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.LogMeasureWeights.ConePointAverages.MeasurableLeC

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : MixedSampleSpace → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : MixedSampleSpace → ZMod (p ^ n)}

section measurableCoeNnrealReal

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem gamEqZero_8 (hUI : ∀ i, U i ⊆ windowRange p) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∉ windowRange p) :
    gam_6 U γ m μ = 0 := by
  simp [gam_6, gamEqZero_4 (hUI _) hμ]

theorem integrableEqMeasurePrime (hW : IooCondition) (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ windowRange p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) :
    Integrable (fun μ => (gam_6 U γ m μ : ℝ)) (logMeasure p) ∧
      weightMass p (gam_6 U γ m) = ∑ i, (γ m i : ℝ) * weightMass p (gam (U i)) := by
  have he : (fun μ => (gam_6 U γ m μ : ℝ)) = fun μ => ∑ i, (γ m i : ℝ) * (gam (U i) μ : ℝ) := by
    funext μ; simp [gam_6]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (integrableGtGam hW (measurableSetInProof_34 i) (hUI i)).const_mul _
  · unfold weightMass
    rw [he, integral_finsetSum _ fun i _ => (integrableGtGam hW (measurableSetInProof_34 i) (hUI i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem rangeIdentity_42 (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), X m = ∑ m ∈ Finset.range n, (m : ℝ) * X m := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun m => Finset.range m)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro j m
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hm, hjm⟩; exact ⟨hjm, hm⟩
    · rintro ⟨hjm, hm⟩; exact ⟨by omega, hm, hjm⟩

theorem rangeIdentity_63 (hW : IooCondition) (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ windowRange p) (γ : ℕ → ι → ℝ≥0)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : MeasurableCondition n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ windowRange p, rangeFilter_2 n U γ φ m μ + e * gam_6 U γ m μ = C m μ) :
    eNNRealLeMetric p n C = eNNRealLeMetric p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * weightMass p (gam_6 U γ m) := by
  obtain ⟨measurableInProof_43, ⟨B, hB⟩, -, -⟩ := hφ
  have hj : ∀ j, weightMass p (ZeroFreeHalfPlane.aevalEqRange p (C j)) = weightMass p (ZeroFreeHalfPlane.aevalEqRange p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), weightMass p (gam_6 U γ m) + e * weightMass p (gam_6 U γ j) := by
    intro j
    have hf : (fun μ => (ZeroFreeHalfPlane.aevalEqRange p (C j) μ : ℝ)) = fun μ => ((ZeroFreeHalfPlane.aevalEqRange p (φ j) μ : ℝ) +
        ∑ m ∈ (Finset.range n).filter (j < ·), (gam_6 U γ m μ : ℝ)) + e * (gam_6 U γ j μ : ℝ) := by
      funext μ
      by_cases hμ : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
        rw [← hC j μ hμ]
        simp [rangeFilter_2]
      · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, gamEqZero_8 hUI γ _ hμ]
    have hi1 := integrableGtMeasure_6 (p := p) (measurableInProof_43 j) (C := B) fun μ _ => hB j μ
    have hi2Impl : Integrable (fun μ => ∑ m ∈ (Finset.range n).filter (j < ·), (gam_6 U γ m μ : ℝ)) (logMeasure p) :=
      integrable_finsetSum _ fun m _ => (integrableEqMeasurePrime hW measurableSetInProof_34 hUI γ m).1
    have h3 := (integrableEqMeasurePrime hW measurableSetInProof_34 hUI γ j).1.const_mul (e : ℝ)
    unfold weightMass
    rw [hf]
    calc ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (gam_6 U γ m μ : ℝ) +
            e * (gam_6 U γ j μ : ℝ)) ∂logMeasure p
        = ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (gam_6 U γ m μ : ℝ)) ∂logMeasure p +
            ∫ μ, e * (gam_6 U γ j μ : ℝ) ∂logMeasure p := integral_add (hi1.add hi2Impl) h3
      _ = _ := by
        rw [integral_add hi1 hi2Impl, integral_finsetSum _ fun m _ => (integrableEqMeasurePrime hW measurableSetInProof_34 hUI γ m).1,
          integral_const_mul]
  unfold ZeroFreeHalfPlane.Cone.eNNRealLeMetric
  simp only [hj, Finset.sum_add_distrib, rangeIdentity_42, ← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem measurePrimeIdentity_11 (hUI : ∀ i, U i ⊆ windowRange p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ windowRange p, c * gam_6 U γ m μ = g μ) :
    weightMass p (ZeroFreeHalfPlane.aevalEqRange p g) = c * weightMass p (gam_6 U γ m) := by
  have hf : (fun μ => (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ)) = fun μ => (c : ℝ) * (gam_6 U γ m μ : ℝ) := by
    funext μ
    by_cases hμ : μ ∈ windowRange p
    · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, ← hg μ hμ, NNReal.coe_mul]
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, gamEqZero_8 hUI γ _ hμ]
  unfold weightMass
  rw [hf, integral_const_mul]

theorem measurePrimeLeMin (hW : IooCondition) (measurableSetInProof_34 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ windowRange p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ windowRange p, c * gam_6 U γ m μ = g μ) (t : ℝ≥0) {hi : ι → ℝ}
    (hMem_28 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (ZeroFreeHalfPlane.aevalEqRange p fun μ => min t μ.toNNReal) ≤
      c * ∑ i, (γ m i : ℝ) * ((min t (hi i).toNNReal : ℝ≥0) : ℝ) * weightMass p (gam (U i)) := by
  set w : ℝ → ℝ := fun μ => (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) with hw
  have hwmImpl : Measurable w :=
    measurable_coe_nnreal_real.comp ((measurable_const.min measurable_real_toNNReal).indicator measurableSetInProof)
  have hwb : ∀ μ, 0 ≤ w μ ∧ w μ ≤ t := fun μ => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    by_cases hμ : μ ∈ windowRange p
    · simp only [hw, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [hw, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
  have hf : (fun μ => (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ)) =
      fun μ => (c : ℝ) * ∑ i, (γ m i : ℝ) * ((gam (U i) μ : ℝ) * w μ) := by
    funext μ
    by_cases hμ : μ ∈ windowRange p
    · simp only [hw]
      rw [show (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) = g μ by simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ], ← hg μ hμ]
      simp only [gam_6, NNReal.coe_mul, NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp [hw, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, gamEqZero_4 (hUI _) hμ]
  have hint : ∀ i, Integrable (fun μ => (gam (U i) μ : ℝ) * w μ) (logMeasure p) := fun i =>
    integrableMeasure_2 (p := p) ((measurable_coe_nnreal_real.comp (measurableGam_4 (measurableSetInProof_34 i))).mul hwmImpl) (p * t) fun μ => by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg (hwb μ).1]
      exact mul_le_mul (multiplicativeIff hW (hUI i) μ) (hwb μ).2 (hwb μ).1 (Nat.cast_nonneg p)
  unfold weightInner
  rw [hf, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c.2
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (γ m i).2
  unfold weightMass
  rw [← integral_const_mul]
  refine integral_mono (hint i) ((integrableGtGam hW (measurableSetInProof_34 i) (hUI i)).const_mul _) fun μ => ?_
  by_cases hμ : μ ∈ U i
  · have hMvPolynomialIdentity_16 := hUI i hμ
    have hμ0 : 0 ≤ μ := by linarith [hMvPolynomialIdentity_16.1]
    simp only [hw, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hMvPolynomialIdentity_16, gam, Set.indicator_of_mem hμ, NNReal.coe_min,
      Real.coe_toNNReal _ hμ0]
    have h1 : min (t : ℝ) μ ≤ min (t : ℝ) ((hi i).toNNReal : ℝ) :=
      min_le_min_left _ ((hMem_28 i μ hμ).trans (Real.le_coe_toNNReal _))
    nlinarith
  · simp [gam, Set.indicator_of_notMem hμ]

end measurableCoeNnrealReal

end ZeroFreeHalfPlane.CoeMinMeasurableCoeNnrealRealTheory
