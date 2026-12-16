module
public import P.LogMeasureWeights.ConePointAverages.CardIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))

theorem cardIdentity_135 (y : M.F) (s : OnePoint (ZMod p)) : fibZMod p N (fun _ => y) s = (N.card : ℝ≥0) • y := by
  have h := cardIdentity_52 N (z := fun _ => (0 : M.F)) (V := y) s (by simp [OnePointMeasurableRealToNNRealTheory.valueEqZero_38 N s])
  simpa [OnePointMeasurableRealToNNRealTheory.valueEqZero_38 N s] using h

theorem submonoidEndIdentity_6 (y : M.F) : subfieldInvFun N (fun _ => y) = submonoidEnd.coeffEqSupport _ ((N.card : ℝ≥0) • y) := by
  have H := submonoidEnd_4 N (fun _ => y)
  have hfin : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) ((N.card : ℝ≥0) • y)).MatrixSubmonoidEndCondition := by
    unfold submonoidEnd.MatrixSubmonoidEndCondition
    rw [submonoidEnd.matrixEqZero_9]
    exact ENNReal.zero_ne_top
  refine (H.sIdentity_3 hfin ?_).symm
  have hn : radius (subfieldInvFun N fun _ => y) = (N.card : ℝ) * radius y := by
    unfold subfieldInvFun
    rw [submoduleIdentity_7 p _ _ (onePointEmbedding (K := PrimeFieldClosure p) p (OnePoint.infty))]
    have e := cardIdentity_135 N y OnePoint.infty
    unfold fibZMod at e
    rw [e, valuationIdentity_3]
    simp
  rw [submonoidEnd.matrixIdentity_49, Finset.sum_const, Finset.card_map, hn,
    ← matrixEqPow (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) ((N.card : ℝ≥0) • y)), submonoidEnd.matrixIdentity_67, matrixIdentity_9, matrixIdentity_2, matrixEqPow]
  simp only [nsmul_eq_mul, NNReal.coe_natCast]
  nlinarith [sq_nonneg ((N.card : ℝ) * radius y)]

end ZeroFreeHalfPlane.Cone.OnePointConeTheory
