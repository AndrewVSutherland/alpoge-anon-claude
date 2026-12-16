module

public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MoveAct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PairwiseDisjointTheory.PairwiseNodupToListTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.RenamingMemFinsetImageTheory RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem submoduleSystemStep {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : EquivPermCondition g I I') {u : w.A.M.F}
    (h : ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F I) Unit (u.step a)) :
    ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F I') Unit ((g • u).step a) := by
  obtain ⟨τ, hg1, hinv, himgImpl, -⟩ := hg
  have hsymm : ∀ k m, (τ k).symm m = τ k m := fun k m => by
    have h := congrArg Prod.snd (hinv (k, m))
    simp only [equivPerm_4] at h
    rw [Equiv.symm_apply_eq]
    exact h.symm
  let σ : Equiv.Perm MixedAlphabetIndex := ⟨equivPerm_4 τ, equivPerm_4 τ, hinv, hinv⟩
  have hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n := fun _ => rfl
  have algebraMapInProof_147 : g.1 = equivPerm_9 σ hσ := by
    rw [hg1]
    refine Equiv.ext fun ω => funext fun n => Fin.ext ?_
    change ((ω (n.1, (τ n.1).symm n.2) : Fin _) : ℕ) = ((ω (σ.symm n)).cast (sizeIdentity_7 hσ n) : ℕ)
    rw [Fin.coe_cast, hsymm]
    rfl
  have hI : I.image σ = I' := himgImpl
  have h₁ : (coordinatePartition I).move g.1 = coordinatePartition I' := by rw [algebraMapInProof_147, valuationBoundIdentity_7 hσ I, hI]
  have h₂ : (outsidePartition I).move g.1 = outsidePartition I' := by rw [algebraMapInProof_147, moveEqImage hσ I, hI]
  intro a
  rw [stepEqAct_2]
  exact SubmoduleSystem.Hom.matrixNeNatAbs (φ := w.A.act.hom g) (fun U hU => SubmoduleSystem.GeneratedBy.gen (actMembership h₁ h₂ hU)) (h a)

end ArtinLSeries.PairwiseDisjointTheory.PairwiseNodupToListTheory
