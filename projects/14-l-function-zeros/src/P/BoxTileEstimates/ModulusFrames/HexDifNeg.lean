module

public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamImpl

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

open Classical in
def submoduleInProof_179 (y : FamImpl w (Γ × Δ)) (X : MixedSampleSpace → Δ) : w.A.M.F :=
  if h : ∃ C : MixedSampleSpace → Γ, IsUniformLocal (pairVariables C X) then projFixedByStabilizer X (y.Y (pairVariables h.choose X)) else 0

theorem submoduleIdentity_88 (y : FamImpl w (Γ × Δ)) (C : MixedSampleSpace → Γ) (X : MixedSampleSpace → Δ) (h : IsUniformLocal (pairVariables C X)) :
    submoduleInProof_179 y X = projFixedByStabilizer X (y.Y (pairVariables C X)) := by
  have hex : ∃ C : MixedSampleSpace → Γ, IsUniformLocal (pairVariables C X) := ⟨C, h⟩
  rw [submoduleInProof_179, dif_pos hex]
  obtain ⟨g, hMaxEqAdd, hSubmoduleSubfieldIdentity_2⟩ := IsUniformLocal.residualByPowEqDecayLog hex.choose_spec h
  have hfix : IsFixedByStabilizer X (projFixedByStabilizer X (y.Y (pairVariables hex.choose X))) := MatrixTranslateIsSymmPhaseCases.submoduleMatrix_11 X _
  have hp : moveVar g (pairVariables hex.choose X) = pairVariables (moveVar g hex.choose) (moveVar g X) := rfl
  calc projFixedByStabilizer X (y.Y (pairVariables hex.choose X))
      = g • projFixedByStabilizer X (y.Y (pairVariables hex.choose X)) := (hfix g hSubmoduleSubfieldIdentity_2).symm
    _ = projFixedByStabilizer (moveVar g X) (g • y.Y (pairVariables hex.choose X)) := locIdentity_3 g X _
    _ = projFixedByStabilizer X (y.Y (pairVariables C X)) := by rw [y.eqv g _ hex.choose_spec, hp, hMaxEqAdd, hSubmoduleSubfieldIdentity_2]

theorem eqvSubmodule_9 (y : FamImpl w (Γ × Δ)) : Eqv (submoduleInProof_179 y) := by
  intro g X hX
  by_cases hex : ∃ C : MixedSampleSpace → Γ, IsUniformLocal (pairVariables C X)
  · obtain ⟨C, hC⟩ := hex
    have hp : moveVar g (pairVariables C X) = pairVariables (moveVar g C) (moveVar g X) := rfl
    have hC' : IsUniformLocal (pairVariables (moveVar g C) (moveVar g X)) := by rw [← hp]; exact hC.locInProof g
    rw [submoduleIdentity_88 y C X hC, submoduleIdentity_88 y _ _ hC', locIdentity_3, y.eqv g _ hC, hp]
  · have hex' : ¬ ∃ C : MixedSampleSpace → Γ, IsUniformLocal (pairVariables C (moveVar g X)) := by
      rintro ⟨C', hC'⟩
      apply hex
      refine ⟨moveVar g⁻¹ C', ?_⟩
      have hu := hC'.locInProof g⁻¹
      have hp : moveVar g⁻¹ (pairVariables C' (moveVar g X)) = pairVariables (moveVar g⁻¹ C') (moveVar g⁻¹ (moveVar g X)) := rfl
      rwa [hp, ILeSqrtOfSqLeTheory.eIdentity] at hu
    rw [submoduleInProof_179, dif_neg hex, submoduleInProof_179, dif_neg hex', valueEqZero_4]

theorem submoduleEqZero_18 (y : FamImpl w (Γ × Δ)) (X : MixedSampleSpace → Δ) (hX : IsUniformLocal X) : (submoduleInProof_179 y X).firstMoment = 0 := by
  by_cases hex : ∃ C : MixedSampleSpace → Γ, IsUniformLocal (pairVariables C X)
  · obtain ⟨C, hC⟩ := hex
    rw [submoduleIdentity_88 y C X hC]
    exact MatrixTranslateIsSymmPhaseCases.valueEqZero_100 X (y.mean _ hC)
  · rw [submoduleInProof_179, dif_neg hex]
    exact L2Filtration.valueEqZero_6

theorem submoduleMatrixSubmodule_5 (y : FamImpl w (Γ × Δ)) (X : MixedSampleSpace → Δ) (hX : IsUniformLocal X) : IsFixedByStabilizer X (submoduleInProof_179 y X) := by
  by_cases hex : ∃ C : MixedSampleSpace → Γ, IsUniformLocal (pairVariables C X)
  · obtain ⟨C, hC⟩ := hex
    rw [submoduleIdentity_88 y C X hC]
    exact MatrixTranslateIsSymmPhaseCases.submoduleMatrix_11 X _
  · rw [submoduleInProof_179, dif_neg hex]
    intro g _
    exact valueEqZero_4 g

def proj (y : FamImpl w (Γ × Δ)) : FamImpl w Δ where
  Y := submoduleInProof_179 y
  eqv := eqvSubmodule_9 y
  mean := submoduleEqZero_18 y
  fix := submoduleMatrixSubmodule_5 y

theorem projIdentity_3 (y : FamImpl w (Γ × Δ)) (C : MixedSampleSpace → Γ) (X : MixedSampleSpace → Δ) (h : IsUniformLocal (pairVariables C X)) :
    (proj y).Y X = projFixedByStabilizer X (y.Y (pairVariables C X)) :=
  submoduleIdentity_88 y C X h

end FamImpl

end ArtinLSeries
