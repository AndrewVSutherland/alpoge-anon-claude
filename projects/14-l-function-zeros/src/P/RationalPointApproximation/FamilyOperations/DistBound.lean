module
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueGeometry.SplittingSteps.FibClip
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem distBound_102 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (y : w.A.M.F) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → dist y (BinaryForms.roundedTruncation R y) ≤ 2 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (ResidueGeometry.tendstoGeAtTop y) 1 one_pos
  refine ⟨N, fun R hR => ?_⟩
  have h1 := hN R hR
  have h2 := InjInjectivePadicValNatData.distBound_169 (subEqOne w.A) R y
  rw [dist_comm] at h1
  linarith

end ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory
