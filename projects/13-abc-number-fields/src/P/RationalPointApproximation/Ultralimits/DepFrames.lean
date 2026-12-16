import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.GaussianGeometryMethod.UltralimitSequences.ComapEqValuation

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem nStrictBound_2 (hd : ∀ l, dep l ≤ n) (β : FamElimInrDepNilData dep) : FamElimInrDepNilData.matrixDep β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end Arithmetic.G
