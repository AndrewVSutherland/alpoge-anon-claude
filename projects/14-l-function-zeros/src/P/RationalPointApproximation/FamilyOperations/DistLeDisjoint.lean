module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MoveAct
import P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.DisjointSdiffDisjointUnionRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distLeDisjoint {I A : Finset MixedAlphabetIndex} {y : w.A.M.F} (hy : RenamingDisjointCondition I y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset MixedAlphabetIndex) (u : w.A.M.F), dist y u ≤ ε ∧ Disjoint J (A \ I) ∧
      ∀ t, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration w.A.F J) Unit (u.step t) := by
  classical
  obtain ⟨J0Impl, u0, hd0Impl, -, hw0⟩ := ArithmeticProofFramework.ResidueGeometry.distLeRange_2 y hε
  obtain ⟨σ, hσ1, -, etaInProof_2, hfix⟩ := ArithmeticProofFramework.nIdentity_4 (J0Impl \ I) (A ∪ I)
  have heightLeFinrank : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n := by
    intro n
    have h1 := hσ1 n
    obtain ⟨a, b⟩ := n
    rcases hs : σ (a, b) with ⟨a', b'⟩
    rw [hs] at h1
    simp only at h1
    subst h1
    rfl
  have hAevalIdentity_4 : Renaming (RenamingMemFinsetImageTheory.equivPerm_9 σ heightLeFinrank) ((J0Impl \ I) ∪ (J0Impl \ I).image σ) :=
    RenamingMemFinsetImageTheory.renamingEquivPerm heightLeFinrank (fun n hn => hfix n hn)
  let g : ResidueGeometry.mixedRenamingGroup := ⟨RenamingMemFinsetImageTheory.equivPerm_9 σ heightLeFinrank, _, hAevalIdentity_4⟩
  have isIntegralInProof_188 : Disjoint I ((J0Impl \ I) ∪ (J0Impl \ I).image σ) :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff,
      (etaInProof_2.mono_right (fun x hx => by simp [hx])).symm⟩
  have hgy : g • y = y := hy g _ hAevalIdentity_4 isIntegralInProof_188
  refine ⟨J0Impl.image σ, g • u0, ?_, ?_, ?_⟩
  · calc dist y (g • u0) = dist (g • y) (g • u0) := by rw [hgy]
      _ = dist y u0 := dist_smul g y u0
      _ ≤ ε := hd0Impl
  · rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_sdiff] at hnA
    by_cases hmI : m ∈ I
    · have hm' : m ∉ (J0Impl \ I).image σ := fun hGt_51 =>
        Finset.disjoint_left.1 etaInProof_2 hGt_51 (by simp [hmI])
      have : σ m = m := hfix m (by simp [hmI, hm'])
      exact hnA.2 (by rw [this]; exact hmI)
    · exact Finset.disjoint_left.1 etaInProof_2
        (Finset.mem_image_of_mem σ (Finset.mem_sdiff.2 ⟨hm, hmI⟩)) (by simp [hnA.1])
  · intro t
    rw [stepEqAct_2]
    exact SubmoduleSystem.Hom.matrixNeNatAbs _ (fun U hU => SubmoduleSystem.GeneratedBy.gen (actMembership (RenamingMemFinsetImageTheory.valuationBoundIdentity_7 heightLeFinrank J0Impl)
      (RenamingMemFinsetImageTheory.moveEqImage heightLeFinrank J0Impl) hU)) (hw0 t)

end ArtinLSeries.DisjointSdiffDisjointUnionRightTheory
