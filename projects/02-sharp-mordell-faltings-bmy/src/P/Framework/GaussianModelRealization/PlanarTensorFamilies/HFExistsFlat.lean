module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ElimDistinctLeP
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardElim
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AdjoinIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem hFExistsFlat {F : Flat} (hF : F.IsPositivelyHomogeneous) {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : TagMatrixCondition_4 F r) (h0 : MatrixMoveTagData r)
    {I I' : Finset BinaryIndex} (hd : Disjoint I I') : Nonempty (MatrixTagMatrixData r I I') := by
  obtain ⟨F', hF', hm⟩ := existsFlat F hF
  exact SizedPrimeCondition.IndepCondition.hFExistsFlat ⟨hm, hF, hF', h, h0⟩ hd

end ArithmeticProofFramework.FlatRealization
