import P.PureShimuraVarieties.SiegelSets.BallAnalyticOnNhd
import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition

set_option autoImplicit false
namespace PureShimuraBounds.SiegelSetBounds
open PureShimura
def topInProof_5 (F : ℕ → ℕ) := ValuationSubringIsTranscendenc F fun D R b => ∀ x ∈ D.X, ∀ a : MatrixMvPolynomialCondition D.n ℤ, AdelicGaloisAction.HdImpl D x (zeroLocusGt a) → (∀ i, |a i| ≤ R) → ∃ G q m, SpecialClosureComplexity.AlgebraMapCondition_12 D a b G q m
end PureShimuraBounds.SiegelSetBounds
