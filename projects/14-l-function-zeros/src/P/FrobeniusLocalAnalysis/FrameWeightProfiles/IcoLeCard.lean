module

public import P.GaloisReductionEstimates.UniformModularVariables.SpanRange

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distLeMul_102 (E : LocalResolutionData L) {r q : ℕ} (σ : ℕ → ℝ) (X : MixedSampleSpace → expIdentity E.w.D q)
    (V : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    {δ : ℝ} (hValueNonneg : 0 ≤ δ) (hδ : ∀ j < r, dist (entropyFiltration E.w.W (E.finrankBound (j + 1) X)) (entropyFiltration E.w.W (submoduleExpIdentity_24 E (j + 1) V)) ≤ δ) :
    dist (E.icoInProof σ r X) (spanRange_22 E σ V) ≤ E.A * δ := by
  unfold LocalResolutionData.icoInProof spanRange_22
  refine (distBound_7 _ _ _).trans ?_
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) X))
          ((σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (submoduleExpIdentity_24 E (j + 1) V))
      ≤ ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) * δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [RadialMetricAction.distIdentity, hΔ]
        exact mul_le_mul_of_nonneg_left (hδ j (Finset.mem_range.1 hj)) (sub_nonneg.2 (hσ (Nat.le_succ j)))
    _ = (σ 0 - σ r) * δ := by
        rw [← Finset.sum_mul, Finset.range_eq_Ico, icoEqSub_2 σ (Nat.zero_le r)]
    _ ≤ E.A * δ := by
        rw [h0 r le_rfl, sub_zero]
        exact mul_le_mul_of_nonneg_right (hA 0) hValueNonneg

theorem icoLeCard_3 (E : LocalResolutionData L) {r q : ℕ} (σ : ℕ → ℝ) (X : MixedSampleSpace → expIdentity E.w.D q)
    (V : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    (hU : IsUniformLocal V) {δ : ℝ} (hValueNonneg : 0 ≤ δ)
    (hδ : ∀ j < r, dist (entropyFiltration E.w.W (E.finrankBound (j + 1) X)) (entropyFiltration E.w.W (submoduleExpIdentity_24 E (j + 1) V)) ≤ δ) :
    radius (E.icoInProof σ r X) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 +
        E.A * δ * (2 * Real.sqrt (Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2) +
          E.A * δ) := by
  set B := Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 with hB
  have hC := spanRangeLeCard E σ hσ h0 hU
  have hd := distLeMul_102 E σ X V hσ h0 hA hValueNonneg hδ
  have hn0Impl : 0 ≤ radius (spanRange_22 E σ V) := dist_nonneg
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hC
  have hs : radius (spanRange_22 E σ V) ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hC
  have ht : radius (E.icoInProof σ r X) ≤ Real.sqrt B + E.A * δ := by
    have := dist_triangle (E.icoInProof σ r X) (spanRange_22 E σ V) 0
    unfold radius
    linarith [show dist (spanRange_22 E σ V) 0 = radius (spanRange_22 E σ V) from rfl]
  have hP0 : 0 ≤ radius (E.icoInProof σ r X) := dist_nonneg
  have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have hFinrankEqMulLeMulOfNonnegLeft : 0 ≤ (E.A : ℝ) * δ := mul_nonneg E.A.2 hValueNonneg
  calc radius (E.icoInProof σ r X) ^ 2 ≤ (Real.sqrt B + E.A * δ) ^ 2 := pow_le_pow_left₀ hP0 ht 2
    _ = B + E.A * δ * (2 * Real.sqrt B + E.A * δ) := by rw [add_sq, hsq]; ring

end ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory

end
