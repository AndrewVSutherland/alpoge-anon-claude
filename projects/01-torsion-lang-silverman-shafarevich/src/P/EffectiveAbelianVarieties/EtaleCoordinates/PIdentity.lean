import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExpLtMatrix

namespace ThetaConstants.subgroupRingAut

open AlgebraicNumberSetting AllData Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits MulLeProductMapTheory OpenPartialHomeomorphClosedPointTheory TensorProduct hSubmoduleZModEqLeAddLeft
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem pIdentity_18 (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) : ∃ S : Finset AlgebraicNumbers, ∀ g : DualCondition K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  exact expLtMatrix P

end ThetaConstants.subgroupRingAut
