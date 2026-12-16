module
public import P.Framework.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import P.Framework.GaussianModels.StepRankIntegrals.GaussianSeedModelTop
import P.Framework.GaussianModels.StepRankIntegrals.EvalSub

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction FiniteMassSubmoduleSystem

namespace GaussianSeedModel
variable {m : GaussianSeedModel MixedAlphabetIndex} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ)
  {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)
include hJImpl h r

theorem IsAdmissibleSubringCondition.topMass {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration F I) ι S)
    (hT : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration F I') κ T) : rank (M := M) (S.rectProd T) = rank S * rank T := by
  have B : ∀ n : ℕ, SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    Classical.choice <| hCHl m.mass (m.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _)
      (m.stepConditionTop I) (m.stepConditionTop I') (m.topEqZero_3 I) (m.topEqZero_3 I') (m.topEqZero_5 hI) (m.topEqZero_5 hI') n
      (by positivity)
  refine evalSubInProof (l := atTop) (p := fun a => a.1.1.IsFiltrationOn I) (p' := fun a => a.1.1.IsFiltrationOn I')
    (fun w => r.tendstoGt_8 aevalIffImpMap h atTop (fun x => x.IsFiltrationOn I ∨ x.IsFiltrationOn I')
      (fun x hx => hx.elim (fun hx => ⟨I, hx⟩) (fun hx => ⟨I', hx⟩)) (.inl PartitionPath.aevalIff_6)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => approxEqZero (B n))
      (fun s hs => hJImpl.tendstoGtApprox hd B s hs) w)
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.IsFiltrationOn I)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.atTopLift] with n hn
    exact stepConditionApprox_2 (B n) hx (by simpa using hn) b
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.IsFiltrationOn I')
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.atTopLift] with n hn
    exact stepConditionApprox (B n) hd hx (by simpa using hn) b
  · refine SubmoduleSystem.GeneratedBy.mono ?_ hS
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, b), hx⟩, rfl⟩
  · refine SubmoduleSystem.GeneratedBy.mono ?_ hT
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, b), hx⟩, rfl⟩

theorem IsAdmissibleSubringCondition.infiniteExistsNotMemFinset : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨a, ha⟩ : ∃ a : MixedAlphabetIndex, a ∉ I ∪ I' := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  obtain ⟨b, hb⟩ : ∃ b : MixedAlphabetIndex, b ∉ insert a (I ∪ I') := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  have up : ∀ {K : Finset MixedAlphabetIndex} (c : MixedAlphabetIndex) {μ : Type} [Fintype μ] {X : M.Sub μ},
      SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration F K) μ X → SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration F (insert c K)) μ X :=
    fun c => SubmoduleSystem.GeneratedBy.mono <| by
      rintro _ ⟨x, t, hx, hK, rfl⟩
      exact .gen ⟨x, t, hx, hK.elimConditionMonoFinite (Finset.subset_insert c _), rfl⟩
  refine IsAdmissibleSubringCondition.topMass hJImpl h r ?_ (Finset.insert_nonempty a I) (Finset.insert_nonempty b I')
    (up a hS) (up b hT)
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha hb
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
  exact ⟨⟨Ne.symm hb.1, ha.2⟩, hb.2.1, hd⟩

end GaussianSeedModel
end ArithmeticProofFramework
