import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.DescentDegreeBounds.Matrix
import P.TranscendenceValuations.DescentDegreeBounds.UncurryRec
import P.TranscendenceValuations.DescentDegreeBounds.CardLeOfEmbeddingSnoc
import P.TranscendenceValuations.DescentDegreeBounds.EquivFinLeOfEqOfLe
import P.TranscendenceValuations.DescentDegreeBounds.UncurryCardLeOfEmbedding
set_option autoImplicit false

namespace SmallPointsDescent.P
end SmallPointsDescent.P
namespace SmallPointsDescentNumberField.P
open SmallPointsDescent SmallPointsDescent.P
variable [matrixInProof_40]
theorem p3Impl (finInProof_2 : CharZeroFamCondition_3) (alg : CharZeroFamCondition) (reg : IsOfFinAddOrderLinearIndependent) (ker : FinrankSubringCondition) (ht : AffineHeightInlIdentityCondition) : subIff :=
  genLow (subgroupCondition finInProof_2 alg reg) (gen alg reg ker) exceptionalInl (cardLeOfAddLeRight ht)
end SmallPointsDescentNumberField.P
