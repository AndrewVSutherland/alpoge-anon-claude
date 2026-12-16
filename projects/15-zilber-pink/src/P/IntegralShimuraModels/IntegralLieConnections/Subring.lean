import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.LieRingLieAlgebraCondition
import P.IntegralShimuraModels.IntegralLieConnections.ChainLengthBound
import P.IntegralShimuraModels.IntegralLieConnections.RestrictScalars

set_option autoImplicit false
namespace PureShimura.IntegralLieConnections

theorem subringInProof_154 : LieTraceCondition :=
  subringInProof_276
    (by intro L _ _ _ _ H _; exact existsLieSubalgebraRoot H)
    (by intro L _ _ _ _ H _ h h3 hinj α β hα; exact chainLengthBound h h3 hinj α β hα)

end PureShimura.IntegralLieConnections
