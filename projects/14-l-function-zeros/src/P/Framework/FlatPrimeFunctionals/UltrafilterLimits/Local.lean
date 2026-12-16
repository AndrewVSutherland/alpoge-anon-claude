module

public import P.Framework.GaussianModelRealization.FlatEvaluations.Local
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr
import P.Framework.GaussianModelRealization.GaussianModels.ValueNonneg

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {I : Finset BinaryIndex} {E : Finset ℝ}

theorem localMove {x : PartitionPath BinaryIndex} (hx : LocalImpl I E x) {g : Equiv.Perm (SampleSpace BinaryIndex)}
    (hg : Renaming g I) : LocalImpl I E (x.move g) := by
  obtain ⟨hc, hi⟩ := TagDensLeOneTheory.moveInProof_2 ⟨hx.1, hx.2.1⟩ hg
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [PartitionPath.move, hx.2.2.2 s t hs hst hE]

theorem localInProof {x x' : PartitionPath BinaryIndex} (hx : LocalImpl I E x) (hx' : LocalImpl I E x') :
    LocalImpl I E (x.add x') := by
  obtain ⟨hc, hi⟩ := Finset.union_self I ▸ TagDensLeOneTheory.negPosSubsetUnionLeft ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [PartitionPath.add, not_le.mpr hs, not_le.mpr (hs.trans_le hst), ↓reduceIte,
    hx.2.2.2 s t hs hst hE, hx'.2.2.2 s t hs hst hE]

end ArithmeticProofFramework.FlatRealization
