module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.SubmoduleSystemSub
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.SubEqApp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem localResolutionDataNeZero_2 : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.submoduleSystemSub_9
  obtain ⟨C, ⟨e⟩⟩ := LatticeSystem.existsClosedsMvPolynomial P.N P.powDvdIdeal
  exact P.localResolutionDataNeZero_2 e

end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
