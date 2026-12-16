import P.GaussianGeometryEstimates.IndependenceAndRenaming.ArithmeticCondition
import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
import P.Framework.GaussianModelRealization.GaussianModels.Closed
import P.Framework.GaussianModelRealization.PartitionPaths.DisjointEqMove
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterCondition.filterInProof.AtTopHQCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0 Arithmetic.E.InlCondition Arithmetic.E.UnivFilterCondition

section Copy
variable {K : Type} [Field K]

def SubmoduleSystemCondition (A : GaussianGeometry K) (I : Finset MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) ι S

theorem SubmoduleSystemCondition.mono {A : GaussianGeometry K} {I J : Finset MixedAlphabetIndex} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : SubmoduleSystemCondition A I S) (le : I ⊆ J) : SubmoduleSystemCondition A J S :=
  SubmoduleSystem.GeneratedBy.mono (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) (𝒱 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.elimConditionMonoFinite le, e⟩) h

theorem atTopSubmoduleSystem {A : GaussianGeometry K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    ∃ I, SubmoduleSystemCondition A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, SubmoduleSystemCondition A I S) →
      (∃ I, SubmoduleSystemCondition A I T) →
      ∃ I, SubmoduleSystemCondition A I S ∧ SubmoduleSystemCondition A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

theorem disjointEqValuationBound (A : GaussianGeometry K) (prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (uniformMordellCountSharpEqRoot : ∀ a, A.IsStepGenerated (y.step a)) (mean : y.firstMoment = 0)
    (N : Finset MixedAlphabetIndex) :
    ∃ (g : ArithmeticProofFramework.renamingGroup MixedAlphabetIndex) (I I' : Finset MixedAlphabetIndex), N ⊆ I ∧ Disjoint I I' ∧ (coordinatePartition I).move g.1 = coordinatePartition I' ∧
      dist y (A.actFiltration g y) ^ 2 = 2 * RadialMetricAction.radius y ^ 2 := by
  choose! J hJImpl using fun (S : A.M.Sub Unit) (hS : A.IsStepGenerated S) => atTopSubmoduleSystem hS
  obtain ⟨I', g, hd, -, hSetoid_3, hSdiffSubsetIdentity⟩ := KerMkEqBijectiveOfFiniteTheory.disjointEqMove (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, SubmoduleSystemCondition A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (hJImpl _ (uniformMordellCountSharpEqRoot a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have hcovInProof : ∀ a, SubmoduleSystemCondition A I' ((A.actFiltration g y).step a) := fun a =>
    (A.act.hom g).matrixNeNatAbs (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hSetoid_3 hSdiffSubsetIdentity, e ▸ A.act_step_eq_step_move g x b hx⟩) (on a)
  have zero : ∀ I a, SubmoduleSystemCondition A I ((0 : A.M.F).step a) := fun I a => by
    rw [L2Filtration.stepEqBot]
    split_ifs
    exacts [SubmoduleSystem.GeneratedBy.top _, SubmoduleSystem.GeneratedBy.bot _]
  have signIdentity := FiniteMassSubmoduleSystem.Indep.distIdentity_29 (prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) A.mass on
      (zero _)
    (zero _) hcovInProof (mean.trans L2Filtration.valueEqZero_6.symm)
  rw [boxEqTop, xIdentity, dist_comm 0, ← RadialMetricAction.radius, ← RadialMetricAction.radius, ← matrixEqPow (A.actFiltration g y), A.matrixIdentity_34,
      matrixEqPow] at signIdentity
  exact ⟨g, _, I', Finset.subset_union_right, hd, hSetoid_3, signIdentity.trans (two_mul _).symm⟩

end Copy

theorem dependsOnInProof_5 {Γ : Type} {g : subgroupEquiv} {I I' N : Finset MixedAlphabetIndex} (hN : N ⊆ I)
    (mv : (coordinatePartition I).move g.1 = coordinatePartition I') (E : MixedSampleSpace → Γ) (hE : DependsOn E (N : Set MixedAlphabetIndex)) :
    DependsOn (moveVar g E) (I' : Set MixedAlphabetIndex) := by
  intro ω ω' e
  have h1 : (coordinatePartition I') ω ω' := ElimCondition.valuationBoundIff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := ElimCondition.valuationBoundIff.1 (ElimCondition.elimInrIff.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem subMass_3 : SubgroupEquivDisjointCondition := by
  intro A y hy N
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have powLeAck : (Set.range y.shiftByNegFirstMoment.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.firstMoment, rfl⟩)
  have words' : ∀ a, A.toGaussianGeometry.IsStepGenerated (y.shiftByNegFirstMoment.step a) := fun a => hy.2 (a - -y.firstMoment)
  obtain ⟨g, I, I', hN, hd, mv, signIdentity⟩ :=
    disjointEqValuationBound A.toGaussianGeometry A.prod powLeAck words' (L2Filtration.valueEqZero_13 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => dependsOnInProof_5 hN mv E hE⟩
  have psiLeEq : (A.actFiltration g y).shiftByNegFirstMoment = A.actFiltration g y.shiftByNegFirstMoment := by
    show (A.actFiltration g y).shift (-(A.actFiltration g y).firstMoment) = A.actFiltration g (y.shift (-y.firstMoment))
    rw [A.toGaussianGeometry.subgroupEquivMatrixEq, A.toGaussianGeometry.natAbsIdentity_3]
  show dist y (A.actFiltration g y) ^ 2 = 2 * radius y.shiftByNegFirstMoment ^ 2
  rw [L2Filtration.distIdentity_12 hm, psiLeEq, A.toGaussianGeometry.subgroupEquivMatrixEq, sub_self, zero_pow two_ne_zero, add_zero]
  exact signIdentity

theorem subMass : ArithmeticCondition_85 := fun _ _ => subMass_3

end Arithmetic.E.UnivFilterCondition.filterInProof.AtTopHQCondition
