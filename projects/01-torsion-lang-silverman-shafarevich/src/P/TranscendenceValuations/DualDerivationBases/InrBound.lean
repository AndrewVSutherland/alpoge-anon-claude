import P.TranscendenceValuations.DualDerivationBases.UncurryL
set_option autoImplicit false

namespace UniformBoundedness.MatrixMvPolynomialCondition_3
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal
noncomputable section

theorem inrBound : IsAlgClosedIntermediateField := fun σ _ c h =>
  (σ.wittVector_3 (fun n i t => ∀ m ≤ n, c m i t) (fun _ _ _ _ l a m b => a m (b.trans l)) h).imp fun _ a n =>
    (a n).mono fun _ b => b n le_rfl

end
end UniformBoundedness.MatrixMvPolynomialCondition_3
