module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxProfiles.RationalPointProperty.Chart

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.CoeInvBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem rationalPointSetoid {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (v : SpecAlgebraicClosureCarrier) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q']
    {Y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q)} {R D o σ : ℝ} (hr1 : 1 ≤ r) (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁)
    (hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ σ ^ 2) (realInProof_79 : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ S₁) (hRS : R ≤ S₁)
    (hR : (artinLSeriesCutOutInWeight_2 β r : ℝ) * R + 20 * ((artinLSeriesCutOutInWeight_2 β r : ℝ) + 1) * σ * (1 + Real.log (σ / δ)) + (artinLSeriesCutOutInWeight_2 β r : ℝ) + 3 ≤ S₁)
    (hD : (artinLSeriesCutOutInWeight_2 β r : ℝ) * D + ((artinLSeriesCutOutInWeight_2 β r : ℝ) + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : RationalPointInProof Y R D o) :
    RationalPointInProof (setoidInProof (β := β) v q' Y) (R + 40 * σ * (1 + Real.log (σ / δ)) + 4) (D + 3 * S₁ ^ 6 * Real.log S)
      (o + 6 * δ) := by
  have hδ1 : δ ≤ 1 := hr.hOneBound
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by have := hr.hPowBound_6; positivity) hr.hLe_9
  have hS0 : (0 : ℝ) ≤ S / 10 ^ 9 := by have := hr.hPowLeS; positivity
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hPowLeS])
  have hK : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hUnfoldIdentity_10 : (artinLSeriesCutOutInWeight_2 β r : ℝ) = (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  have hFinrankIdentity_2 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hValueNonneg_55 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  rw [hUnfoldIdentity_10] at realInProof_79 hR hD
  have kInProof : (0 : ℝ) < (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r := by linarith
  have hL : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  have hX : 0 ≤ σ * (1 + Real.log (σ / δ)) := by positivity
  have hNormLeK : 0 ≤ (r : ℝ) * (S₁ ^ 6 * Real.log S) := mul_nonneg (by linarith) hK
  have h1 := rationalPointSmul hr (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (by simpa [hUnfoldIdentity_10] using realInProof_79) hRS (by
      rcases le_or_gt 0 D with hD0 | hD0
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r - 1) hD0,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r + 3) hK]
      · linarith) h
  simp only [NNReal.coe_natCast] at h1
  rw [hUnfoldIdentity_10] at h1
  have h2 := ArtinLSeries.ShiftedCoefficientFamilies.logLeSqrt (q' := fun _ : SubringOrderExponentTestData Φ β r => q') hr v (2 * r : ℝ≥0)
    (by push_cast; linarith) hσ hPowIdentity_12 hH (by push_cast; nlinarith) (by push_cast; nlinarith) h1
  push_cast at h2
  have h3 := rationalPointSmul hr ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (by
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      rw [hUnfoldIdentity_10]
      have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r by linarith)
      linarith [hr.hPowBound_6]) (by nlinarith) (by nlinarith) h2
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h3
  rw [hUnfoldIdentity_10] at h3
  refine rationalPoint h3 ?_ ?_ ?_
  · have key : ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r) * R + δ + 20 * ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r + 1) * σ * (1 + Real.log (σ / δ)) +
        (artinLSeriesCutOutInWeight β r : ℝ) + 2 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r) * (R + 40 * σ * (1 + Real.log (σ / δ)) + 4 - δ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r - 1) hX,
        mul_le_mul_of_nonneg_right hδ1 kInProof.le]
    have := (inv_mul_le_iff₀ kInProof).2 key
    nlinarith
  · have key : ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r) * D + S₁ ^ 6 * Real.log S + ((artinLSeriesCutOutInWeight β r : ℝ) + 2) * (S₁ ^ 6 * Real.log S) ≤
        ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r) * (D + 2 * (S₁ ^ 6 * Real.log S)) := by
      nlinarith [mul_nonneg hValueNonneg_55 hK]
    have := (inv_mul_le_iff₀ kInProof).2 key
    nlinarith
  · have key : ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r) * o + δ + (2 * ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r) + (artinLSeriesCutOutInWeight β r : ℝ) + 3) * δ ≤
        ((artinLSeriesCutOutInWeight β r : ℝ) + 2 * r) * (o + 5 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hδ1 kInProof.le, mul_nonneg hValueNonneg_55 hValueNonneg.le]
    have := (inv_mul_le_iff₀ kInProof).2 key
    nlinarith

end ArtinLSeries.CutOutInWeightImpl.CoeInvBoxTheory
