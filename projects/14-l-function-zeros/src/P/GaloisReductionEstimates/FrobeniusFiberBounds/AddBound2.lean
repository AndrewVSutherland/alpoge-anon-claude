module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.SubmonoidEndLeMatrix

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field.OrderLinearOrderCondition

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem addBound_294 (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : MonotoneCharZeroCondition p M} (hfin : hb.MatrixSubmonoidEndCondition)
    {D m o₁ o₂ θ submonoidEndOnePoint mvPolynomialDistinct_4 S : ℝ} (h0 : D + t * m - o₁ ≤ submonoidEnd.isIntegralToSubring ((0 : K) : OnePoint K) (t • F) hb + mvPolynomialDistinct_4)
    (hw : conePairing (hb.ringHomBound w) F ≤ m + θ) (torsionPoints : hb.ringHomEqSupport + S ≤ D + o₂) (hS : submonoidEndOnePoint ≤ S) :
    submonoidEndOnePoint ≤ mvPolynomialDistinct_4 + o₁ + o₂ + t * θ := by
  have h1 := submonoidEndLeMatrix_2 p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : conePairing (hb.ringHomBound w) (t • F) = t * conePairing (hb.ringHomBound w) F := matrixIdentity_2 _ _ _
  have h3 : (t : ℝ) * conePairing (hb.ringHomBound w) F ≤ t * (m + θ) := mul_le_mul_of_nonneg_left hw t.2
  nlinarith

end ArtinLSeries.ResidueInvariance
