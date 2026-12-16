module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeasurableSetIocIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem logLeSpan (w : PairMemDomUpperData) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (p : ι → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).firstMoment = 0) {R δ : ℝ} (B e : ι → ℝ) (hp : ∀ i ∈ s, w.IsHomogeneousSubalgebraCondition (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A) :
    ∑ i ∈ s, boundedDegreeMembership ν (p i) - ∑ i ∈ s, B i - N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) -
        2 * (∑ i ∈ s, e i + 4 * N * δ) * suppLog_2 ν ≤ boundedDegreeMembership ν (boxSum s p) := by
  classical
  obtain ⟨v, hvImpl, hdist, hSuppLogEqLog⟩ := isRatLeSuppLog_2 w s hs p hp0 B e hp hδ hδ1 hR rfl rfl
  have hD : 0 ≤ w.d.D v := w.d.valueNonneg_4 hvImpl.fin
  have h1 := hSuppLogEqLog ν
  rw [suppLogEqHeight, Finset.sum_sub_distrib] at h1
  have htsImpl := valueNonneg_25 ν
  have h2 := (abs_le.mp (distUnfold ν v (boxSum s p))).2
  have h3 := mul_le_mul_of_nonneg_right hdist htsImpl
  have hE0 : 0 ≤ ∑ i ∈ s, e i + 4 * N * δ := le_trans dist_nonneg hdist
  have h4 := mul_nonneg hE0 htsImpl
  nlinarith

end ArtinLSeries.MeasurableSetIocIndicatorTheory

end
