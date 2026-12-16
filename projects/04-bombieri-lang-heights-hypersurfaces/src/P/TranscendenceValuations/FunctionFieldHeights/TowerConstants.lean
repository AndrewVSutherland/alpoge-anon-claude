import P.TranscendenceValuations.FunctionFieldHeights.ValueGroupBound
import P.TranscendenceValuations.FunctionFieldHeights.ValuationSubringDistinct
import P.TranscendenceValuations.FunctionFieldHeights.ValuationIdentity
import P.TranscendenceValuations.FunctionFieldHeights.CoeMkSubsetAdjoin
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

namespace SubringAppAlgCoeMkData
variable {S : EvenAevalIdentityValuationData AlgebraicClosureCarrier} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (T : SubringAppAlgCoeMkData S Ω)
end SubringAppAlgCoeMkData

structure TowerConstantsImpl (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (x : S.ι → AlgebraicClosureCarrier) (σ : UltrafilterTendstoAtTopRepData) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] extends SubringAppAlgCoeMkData S Ω where
  n : σ.I → ℕ
  cmp : σ.SubringMapsCondition S.d n
  e : σ.Pt Ω
  mem : ∀ u i, w u i ∈ e.O
  val : ∀ u i, e.val (w u i) = σ.fixedFieldMemIcc S x (fun j => n j - u) i
  faithful : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.fixedFieldMemIcc S x n) P = 0 → aeval (w 0) P = 0
  small : ∀ z ∈ Z, σ.MatrixDerivationCondition (e.val z)

end
end ValuationHeightToolkit
