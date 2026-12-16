module

public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl.MeasurableFromNatMeasurableCoeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.IsSaturatedImpl

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem rangeIdentity_101 (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (r - (i + j)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (i + j + 1 - F) := by
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range F, (r - (i + j))) (r + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect (fun j => r - (r + 1 - 1 - i + j)) F]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  omega

private theorem rangeEqAdd_26 (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j)) - (i + j + 1 - F)) =
      5 * r * (r + 1) * F := by
  have hB : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F,
      ((5 * r + (r - (i + j)) - (i + j + 1 - F)) + (i + j + 1 - F)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j))) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    omega
  simp only [Finset.sum_add_distrib] at hB
  rw [rangeIdentity_101 r F] at hB
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hB
  have h2 : (r + 1) * (F * (5 * r)) = 5 * r * (r + 1) * F := by ring
  omega

omit [Fact p.Prime] in
private theorem integrableGtMeasure_9 {g : ℝ → ℝ≥0} (hg : Measurable g) (C : ℝ≥0) (hC : ∀ μ, g μ ≤ C) :
    Integrable (fun μ => (g μ : ℝ)) (logMeasure p) := by
  refine (integrable_const (C : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
  · exact (measurable_coe_nnreal_real.comp hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, NNReal.abs_eq, NNReal.coe_le_coe]
    exact hC μ

omit [Fact p.Prime] in
private theorem gIdentity_35 {g : ℝ → ℝ≥0} (hf : OfSupportFiniteCoeCondition p n ϖ f) (hg : ∀ μ, f μ = 0 → g μ = 0) :
    ZeroFreeHalfPlane.aevalEqRange p g = g := by
  funext μ
  unfold ZeroFreeHalfPlane.aevalEqRange
  by_cases h : μ ∈ windowRange p
  · exact Set.indicator_of_mem h g
  · have h0 : f μ = 0 := hf.hValueEqZero_3 μ fun hμ => h (hf.hIccInclusion hμ)
    simp [Set.indicator, h, hg μ h0]

theorem coneIdentity_31 (hf : OfSupportFiniteCoeCondition p n ϖ f) : coneInProof_9 p n (matrixInProof_55 r f) = 5 * r * (r + 1) * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (adjoinEqTop f) := by
  classical
  have hMulLeT : ∀ (i : Fin (r + 1)) (j : ℕ), Measurable (matrixInProof_55 r f i j) := fun i j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then
      ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - k) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  have realInProof_59 : ∀ j : ℕ, Measurable (adjoinEqTop f j) := fun j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then (1 : ℝ≥0) else 0)).comp hf.measurable
  have hcTImpl : ∀ (i : Fin (r + 1)) (j : ℕ), ZeroFreeHalfPlane.aevalEqRange p (matrixInProof_55 r f i j) = matrixInProof_55 r f i j := fun i j =>
    gIdentity_35 hf fun μ h0 => by simp [matrixInProof_55, h0]
  have rangeConst : ∀ j : ℕ, ZeroFreeHalfPlane.aevalEqRange p (adjoinEqTop f j) = adjoinEqTop f j := fun j =>
    gIdentity_35 hf fun μ h0 => by simp [adjoinEqTop, h0]
  have hIT : ∀ (i : Fin (r + 1)) (j : ℕ), Integrable (fun μ => (matrixInProof_55 r f i j μ : ℝ)) (logMeasure p) :=
    fun i j => integrableGtMeasure_9 (hMulLeT i j) (6 * r) fun μ => by
      unfold matrixInProof_55
      split_ifs
      · have : 5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast this
      · simp
  have hqhomInProof_4 : ∀ j : ℕ, Integrable (fun μ => (adjoinEqTop f j μ : ℝ)) (logMeasure p) :=
    fun j => integrableGtMeasure_9 (realInProof_59 j) 1 fun μ => by unfold adjoinEqTop; split_ifs <;> simp
  have hL : coneInProof_9 p n (matrixInProof_55 r f) =
      ∫ μ, ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n, (matrixInProof_55 r f i j μ : ℝ) ∂logMeasure p := by
    simp only [coneInProof_9, ZeroFreeHalfPlane.Cone.eNNRealLeMetric, hcTImpl]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIT i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hIT i j]
    rfl
  have hR : ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (adjoinEqTop f) =
      ∫ μ, ∑ j ∈ Finset.range n, (adjoinEqTop f j μ : ℝ) ∂logMeasure p := by
    simp only [ZeroFreeHalfPlane.Cone.eNNRealLeMetric, rangeConst]
    rw [integral_finsetSum _ fun j _ => hqhomInProof_4 j]
    rfl
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  have hF : f μ ≤ n := hf.le μ
  have mulLeAdd : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n, (matrixInProof_55 r f i j μ : ℝ) =
      ((∑ j ∈ Finset.range (f μ), (5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ)) : ℕ) : ℝ) := by
    intro i
    rw [← Finset.sum_range_add_sum_Ico _ hF, Nat.cast_sum]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (matrixInProof_55 r f i j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [matrixInProof_55, this]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < f μ := Finset.mem_range.mp hj
    simp only [matrixInProof_55, this, ↓reduceIte, NNReal.coe_natCast]
  have hG : ∑ j ∈ Finset.range n, (adjoinEqTop f j μ : ℝ) = (f μ : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hF]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (adjoinEqTop f j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [adjoinEqTop, this]
    rw [h0, add_zero]
    rw [Finset.sum_congr rfl fun j hj => (by simp [adjoinEqTop, Finset.mem_range.mp hj] : (adjoinEqTop f j μ : ℝ) = 1)]
    simp
  simp only [mulLeAdd, hG]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (f μ), (5 * r + (r - (i + j)) - (i + j + 1 - f μ))) (r + 1),
    rangeEqAdd_26 r (f μ)]
  push_cast
  ring

end ArtinLSeries.IsSaturatedImpl.MeasurableFromNatMeasurableCoeTheory
