import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem appIdentityMapInv : ArithmeticConditionCondition_61 := by
  intro K _ _ V
  refine ⟨fun D => LatticeChernInequality.appIdentity_2 D V, fun D u h => ⟨LatticeChernInequality.uNeZero h, ?_, fun u' => ?_, fun D' u' h' => ?_⟩,
    fun D u n => ?_, fun ι _ s u hs => ?_⟩
  all_goals simp only [LatticeChernInequality.gEqZero] at *
  · rw [LatticeChernInequality.eqInvOfMulEqOneLeftAddBoundEq, map_inv₀, h]
  · rw [h]
  · rw [LatticeChernInequality.addBound_14, LatticeChernInequality.subIdentity_14, map_mul, map_div₀, h, h']
    exact ⟨rfl, rfl⟩
  · rw [LatticeChernInequality.powIdentity_25, map_pow]
    exact ⟨fun h => by rw [h], fun hn h => LatticeChernInequality.aEqB_12 hn.ne' h⟩
  · rw [LatticeChernInequality.idealInclusionEqUniv hs]

end Arithmetic.Parshin.CanonicalClassInequality
