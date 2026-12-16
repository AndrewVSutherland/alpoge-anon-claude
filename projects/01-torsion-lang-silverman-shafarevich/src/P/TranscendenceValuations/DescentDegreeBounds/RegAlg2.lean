import P.TranscendenceValuations.DescentDegreeBounds.Matrix2
import P.TranscendenceValuations.DescentDegreeBounds.UncurryRec2
import P.TranscendenceValuations.DescentDegreeBounds.CardLeOfEmbeddingSnoc2
import P.TranscendenceValuations.DescentDegreeBounds.EquivFinCastHom
import P.TranscendenceValuations.DescentDegreeBounds.UncurryCardLeOfEmbedding2
set_option autoImplicit false

namespace SmallPointsDescent.P
theorem p3Impl (finInProof_2 : CharZeroFamCondition_3) (alg : CharZeroFamCondition) (reg : IsOfFinAddOrderLinearIndependent) (ker : FinrankSubringCondition) (ht : AffineHeightInlIdentityCondition) : subIff :=
  genLow (subgroupCondition finInProof_2 alg reg) (gen alg reg ker) exceptionalInl (cardLeOfAddLeRight ht)
end SmallPointsDescent.P
