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

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

theorem insertEqAdd {N' : Finset (OnePoint (PrimeFieldClosure p))} {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ N')
    (z : OnePoint (PrimeFieldClosure p) → M.F) (x : M.F) (ξ : MonotoneCharZeroCondition p M) [DecidableEq (OnePoint (PrimeFieldClosure p))] :
    submonoidEnd.TotalDegreeTopCondition (insert s N') (Function.update z s x) ξ = submonoidEnd.TotalDegreeTopCondition N' z ξ + submonoidEnd.isIntegralToSubring s x ξ := by
  unfold submonoidEnd.TotalDegreeTopCondition
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', submonoidEnd.isIntegralToSubring w (Function.update z s x w) ξ = ∑ w ∈ N', submonoidEnd.isIntegralToSubring w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end ZeroFreeHalfPlane.Cone.OnePointConeTheory
