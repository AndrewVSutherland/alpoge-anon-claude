module
public import P.Framework.SubmoduleSystems.L2Filtrations.ResidualByPow
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section SubgroupCoreConditionCondition

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def matrixInProof_367 (F G : K[X]) (δ n : ℕ) : Matrix (Fin (δ * (n - 1) + 1)) (Fin n) K :=
  fun k i => (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k

def famInProof_20 (F G : K[X]) (δ : ℕ) (a : GradedFamily M) : GradedFamily M := fun e =>
  ⨆ (n : ℕ) (u : K[X]) (_ : u.natDegree + (δ * (n - 1) + 1) ≤ e),
    ((a n).map (matrixInProof_367 F G δ n)).map (polyMulMatrix u (δ * (n - 1) + 1) e)

theorem famInProof_32 (F G : K[X]) (δ : ℕ) (a : GradedFamily M) : (famInProof_20 F G δ a).FamIsSaturatedCondition := by
  intro α β e
  simp only [famInProof_20, FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
  have hu' : ((C α * X + C β) * u).natDegree + (δ * (n - 1) + 1) ≤ e + 1 := by
    have h1 : ((C α * X + C β) * u).natDegree ≤ (C α * X + C β).natDegree + u.natDegree :=
      natDegree_mul_le
    have h2 : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
    omega
  refine le_iSup_of_le n (le_iSup_of_le ((C α * X + C β) * u) (le_iSup_of_le hu' ?_))
  rw [SubmoduleSystem.Sub.hIdentity, BinaryForms.matrixIdentity_30, BinaryForms.ComapEqTruncTheory.eIdentity_2 _ hu]

def genFam (F G : K[X]) (δ : ℕ) (𝔟 : SaturatedFamily M) : SaturatedFamily M := SaturatedFamily.gen _ (famInProof_32 F G δ 𝔟.b)

end SubgroupCoreConditionCondition

end ArtinLSeries.SubalgebraAbsoluteValueCondition
