module
public import P.GaloisPrimeEstimates.DepthMeasures.Depth

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open MeasureTheory Set
open scoped ENNReal

theorem measurableGtDepth {m : ℝ} (hm : 0 < m) (μ : ℝ) : Measurable fun c : ℝ => depth m c μ :=
  (antitoneGtDepth hm μ).measurable

end ZeroFreeHalfPlane.DepTauCardDepData
