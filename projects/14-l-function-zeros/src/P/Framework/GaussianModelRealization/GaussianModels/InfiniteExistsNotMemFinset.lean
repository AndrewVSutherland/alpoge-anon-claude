module

public import P.Framework.GaussianModelRealization.GaussianModels.GramRead
public import P.Framework.GaussianModelRealization.GaussianModels.SubSumMatrixCases
import P.Framework.GaussianModelRealization.GaussianModels.AevalIff2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

open TagReadTheory in
theorem singleIdentityHcolsMatrix (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) {I I' : Finset BinaryIndex}
    (hd : Disjoint I I') (w : MatrixTagMatrixData r I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I) ι S) (hT : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I') κ T) :
    FiniteMassSubmoduleSystem.rank (M := m.W.N) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  obtain ⟨ρ'⟩ := PreorderMatrixColTagData.hcolsMatrix w.r
  have L := integralIdentityIdentity_2 (w := w) ρ ρ'
  have hfin (a b) : ρ'.M.rel (ρ'.U a ⊔ ρ'.K b) (ρ'.K b) ≠ ⊤ := by
    have := ρ'.M.rel_map 1 (ρ'.U a) (ρ'.K b); simp_all [PreorderSubMonotoneTagData.relEqENNReal_3]
  obtain ⟨W⟩ := primeLeIcc _ _ _ L.le' (hfin _ _)
  obtain ⟨S', extInProof_4, _, _, U, hU, hS'⟩ := existsSubReadCondition_2 W m h hS
  obtain ⟨T', hTT, _, _, U', hU', hT'⟩ := existsSubReadCondition W m h hT
  rw [L.relIdentity_11 (L.singleIdentity_2 extInProof_4 hTT), L.relIdentity_11 extInProof_4, L.relIdentity_11 hTT, singleIdentityEqFinrank W hU hU' hS' hT']

theorem infiniteExistsNotMemFinset (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (MatrixTagMatrixData r I I')) : IndependentRanksMultiply PartitionPath.IsNonnegativeFiltration m.F :=
  fun I I' hd => singleIdentitySub _ _ (singleIdentityHcolsMatrix h m hd (w I I' hd).some)

end ArithmeticProofFramework.FlatRealization
