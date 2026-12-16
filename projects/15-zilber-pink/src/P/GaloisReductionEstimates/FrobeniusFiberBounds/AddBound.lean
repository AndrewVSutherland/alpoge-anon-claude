module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.SubmonoidEndLeMatrix

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem addBound_227 (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : MonotoneCharZeroCondition p M} (hfin : hb.MatrixSubmonoidEndCondition)
    {D o o' submonoidEndOnePoint mvPolynomialDistinct_4 S : ℝ} (h0 : D - o ≤ submonoidEnd.isIntegralToSubring ((0 : K) : OnePoint K) (t • F) hb + mvPolynomialDistinct_4)
    (hw : conePairing (hb.ringHomBound w) F ≤ o') (torsionPoints : hb.ringHomEqSupport + S ≤ D + o) (hS : submonoidEndOnePoint ≤ S) :
    submonoidEndOnePoint ≤ mvPolynomialDistinct_4 + 2 * o + t * o' := by
  have h1 := submonoidEndLeMatrix_2 p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : conePairing (hb.ringHomBound w) (t • F) = t * conePairing (hb.ringHomBound w) F := matrixIdentity_2 _ _ _
  have h3 : (t : ℝ) * conePairing (hb.ringHomBound w) F ≤ t * o' := mul_le_mul_of_nonneg_left hw t.2
  linarith

end ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
