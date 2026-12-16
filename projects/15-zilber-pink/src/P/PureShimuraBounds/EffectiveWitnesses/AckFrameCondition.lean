import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc

namespace PureShimuraBounds.J
def NormedAddCommGroupNormedSpace_11 (F : Sc) : Prop := ∀ R, ack 7 R ≤ F R
theorem frameInProof_6 : frameInProof 7 0 NormedAddCommGroupNormedSpace_11 := fun _ _ l R => (ackBound_30 7 R).trans (l R)
def NormedAddCommGroupNormedSpace_8 (F : Sc) : Prop := ∀ R, ack 8 R ≤ F R
theorem frameInProof_7 : frameInProof 8 0 NormedAddCommGroupNormedSpace_8 := fun _ _ l R => (ackBound_30 8 R).trans (l R)
def AckFrameCondition_2 (F : Sc) : Prop := ∀ R, ack 9 R ≤ F R
theorem frameInProof_21 : frameInProof 9 0 AckFrameCondition_2 := fun _ _ l R => (ackBound_30 9 R).trans (l R)
def AckFrameCondition (F : Sc) : Prop := ∀ R, ack 10 R ≤ F R
theorem frameInProof_36 : frameInProof 10 0 AckFrameCondition := fun _ _ l R => (ackBound_30 10 R).trans (l R)
end PureShimuraBounds.J
