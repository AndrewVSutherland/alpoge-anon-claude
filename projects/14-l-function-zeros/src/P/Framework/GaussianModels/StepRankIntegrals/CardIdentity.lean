module

public import P.Framework.GaussianModelRealization.GaussianModels.Closed
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
import P.Framework.GaussianModels.StepRankIntegrals.SubLeCard
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.SkelGaussSumVertexParData
open RadialMetricAction FromColsISupSumTheory
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem cardIdentity_46 (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲)
    (c' : SubmoduleSystem.ClosedImpl matrixSub_16) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit)
    (hz : ∀ a, z.step a ∈ matrixSub_16 Unit)
    (β : κ → ℝ) : jd v (fun i => y i ⊞₂ z) β = jd v y β + Fintype.card ρ * z.firstMoment := by
  refine le_antisymm (by simpa [boxMidIdentityEq] using cardBound_27 hm hvImpl z y β) ?_
  rw [stepIdentityEq_2 hm hvImpl, stepIdentityEq_2 hm hvImpl, ← VolumeRealIooOfLeIInfTheory.cardIdentity_29, ← L2Filtration.addIdentity]
  refine L2Filtration.measureIdentityIntegralMonoAeLe (L2Filtration.stepBoundInProof_5 fun a b => ?_)
  rw [stepIdentity_14, FiniteMassSubmoduleSystem.stepIdentity_9, submoduleSystemIdentity_5,
    ← FiniteMassSubmoduleSystem.Indep.submoduleSystemIdentity_22 h c c' _ (hy · _) (hz b), ← submoduleSystemIdentity_5]
  exact monotoneInProof_11 v fun i => (L2Filtration.stepBoundInProof_3 _ _ _ _).trans_eq (by rw [add_sub_right_comm])

end ArithmeticProofFramework.SkelGaussSumVertexParData
