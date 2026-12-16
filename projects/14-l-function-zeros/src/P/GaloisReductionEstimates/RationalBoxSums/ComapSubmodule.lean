module
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialData
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.RationalPointApproximation.BoxShearEstimates.SupportMonomialIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.GaussianModelRealization.PartitionPaths.KerFormValues
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}
namespace FamilyOperations

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem comapGt {f : Γ' → Γ} (hf : SubmoduleCondition_3 f) (X : MixedSampleSpace → Γ') (hX : IsUniformLocal X) :
    IsUniformLocal fun o => f (X o) :=
  hX.comp hf

def comapSubmodule (f : Γ' → Γ) (hf : SubmoduleCondition_3 f) (y : FamImpl w Γ) : FamImpl w Γ' :=
  y.comapSubmodule f (comapGt hf)

end Comap

section Zero

variable {Γ : Type} [Fintype Γ]

theorem eqvSubmodule_8 : Eqv fun _ : MixedSampleSpace → Γ => (0 : w.A.M.F) := by
  intro g _ _
  exact valueEqZero_4 g

theorem valueEqZero_85 : (0 : w.A.M.F).firstMoment = 0 :=
  L2Filtration.valueEqZero_6

theorem submoduleMatrix_41 (X : MixedSampleSpace → Γ) : IsFixedByStabilizer X (0 : w.A.M.F) := by
  intro g _
  exact valueEqZero_4 g

def aevalIff : FamImpl w Γ where
  Y _ := 0
  eqv := eqvSubmodule_8
  mean _ _ := valueEqZero_85
  fix X _ := submoduleMatrix_41 X

def add (y y' : FamImpl w Γ) : FamImpl w Γ := y.famInProof_4 y'

end Zero

section comapInProof_13

variable {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem valueEqZero_63 (Z : MixedSampleSpace → Θ) (hZImpl : Loc Z) : (entropyFiltration w.A.toGaussianGeometry Z).firstMoment = 0 :=
  (w.A.toGaussianGeometry.normIdentity (setoidKer hZImpl)).1

theorem eqvSubmodule_5 (ρ : ℝ≥0) (φ : Γ → Θ) (y : FamImpl w Γ) :
    Eqv fun X : MixedSampleSpace → Γ => y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o) := by
  intro g X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  simp only
  rw [isometrySmulLipschitzWithEq, smul_comm, locIdentity g hL, y.eqv g X hX]
  rfl

theorem valueEqZero_289 (ρ : ℝ≥0) (φ : Γ → Θ) (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    (y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)).firstMoment = 0 := by
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, y.mean X hX, valueEqZero_63 _ hL, mul_zero, add_zero]

theorem submoduleMatrixGt_6 (ρ : ℝ≥0) (φ : Γ → Θ) (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    IsFixedByStabilizer X (y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) := by
  have h₁ := y.fix X hX
  have hL : Loc fun o => φ (X o) := hX.1.comp φ
  have h₂ : IsFixedByStabilizer X (entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) :=
    (submoduleMatrix_3 hL).mono fun ω ω' h => congrArg φ h
  intro g hg
  rw [isometrySmulLipschitzWithEq, smul_comm, h₁ g hg, h₂ g hg]

def distDistBound (ρ : ℝ≥0) (φ : Γ → Θ) (y : FamImpl w Γ) : FamImpl w Γ where
  Y X := y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)
  eqv := eqvSubmodule_5 ρ φ y
  mean := valueEqZero_289 ρ φ y
  fix := submoduleMatrixGt_6 ρ φ y

end comapInProof_13

section Push

variable {Γ Φ : Type} [Fintype Γ] [Fintype Φ]

open Classical in
def submoduleInProof_145 (y : FamImpl w (Γ × Φ)) (X : MixedSampleSpace → Γ) : w.A.M.F :=
  if h : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables X U) then projFixedByStabilizer X (y.Y (pairVariables X h.choose)) else 0

theorem submoduleIdentity_151 (y : FamImpl w (Γ × Φ)) (X : MixedSampleSpace → Γ) (U : MixedSampleSpace → Φ) (h : IsUniformLocal (pairVariables X U)) :
    submoduleInProof_145 y X = projFixedByStabilizer X (y.Y (pairVariables X U)) := by
  have hex : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables X U) := ⟨U, h⟩
  rw [submoduleInProof_145, dif_pos hex]
  obtain ⟨g, hSubmoduleSubfieldIdentity_2, hgU⟩ := IsUniformLocal.residualByPowEqDecayLog hex.choose_spec h
  have hfix : IsFixedByStabilizer X (projFixedByStabilizer X (y.Y (pairVariables X hex.choose))) := MatrixTranslateIsSymmPhaseCases.submoduleMatrix_11 X _
  have hp : moveVar g (pairVariables X hex.choose) = pairVariables (moveVar g X) (moveVar g hex.choose) := rfl
  calc projFixedByStabilizer X (y.Y (pairVariables X hex.choose))
      = g • projFixedByStabilizer X (y.Y (pairVariables X hex.choose)) := (hfix g hSubmoduleSubfieldIdentity_2).symm
    _ = projFixedByStabilizer (moveVar g X) (g • y.Y (pairVariables X hex.choose)) := locIdentity_3 g X _
    _ = projFixedByStabilizer X (y.Y (pairVariables X U)) := by rw [y.eqv g _ hex.choose_spec, hp, hSubmoduleSubfieldIdentity_2, hgU]

theorem eqvSubmodule_11 (y : FamImpl w (Γ × Φ)) : Eqv (submoduleInProof_145 y) := by
  intro g X hX
  by_cases hex : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables X U)
  · obtain ⟨U, hU⟩ := hex
    have hp : moveVar g (pairVariables X U) = pairVariables (moveVar g X) (moveVar g U) := rfl
    have hU' : IsUniformLocal (pairVariables (moveVar g X) (moveVar g U)) := by rw [← hp]; exact hU.locInProof g
    rw [submoduleIdentity_151 y X U hU, submoduleIdentity_151 y _ _ hU', locIdentity_3, y.eqv g _ hU, hp]
  · have hex' : ¬ ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables (moveVar g X) U) := by
      rintro ⟨U', hU'⟩
      apply hex
      refine ⟨moveVar g⁻¹ U', ?_⟩
      have hu := hU'.locInProof g⁻¹
      have hp : moveVar g⁻¹ (pairVariables (moveVar g X) U') = pairVariables (moveVar g⁻¹ (moveVar g X)) (moveVar g⁻¹ U') := rfl
      rwa [hp, ILeSqrtOfSqLeTheory.eIdentity] at hu
    rw [submoduleInProof_145, dif_neg hex, submoduleInProof_145, dif_neg hex', valueEqZero_4]

theorem submoduleEqZero_20 (y : FamImpl w (Γ × Φ)) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : (submoduleInProof_145 y X).firstMoment = 0 := by
  by_cases hex : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables X U)
  · obtain ⟨U, hU⟩ := hex
    rw [submoduleIdentity_151 y X U hU]
    exact MatrixTranslateIsSymmPhaseCases.valueEqZero_100 X (y.mean _ hU)
  · rw [submoduleInProof_145, dif_neg hex]
    exact L2Filtration.valueEqZero_6

theorem submoduleMatrixSubmodule_6 (y : FamImpl w (Γ × Φ)) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : IsFixedByStabilizer X (submoduleInProof_145 y X) := by
  by_cases hex : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables X U)
  · obtain ⟨U, hU⟩ := hex
    rw [submoduleIdentity_151 y X U hU]
    exact MatrixTranslateIsSymmPhaseCases.submoduleMatrix_11 X _
  · rw [submoduleInProof_145, dif_neg hex]
    intro g _
    exact valueEqZero_4 g

def push (y : FamImpl w (Γ × Φ)) : FamImpl w Γ where
  Y := submoduleInProof_145 y
  eqv := eqvSubmodule_11 y
  mean := submoduleEqZero_20 y
  fix := submoduleMatrixSubmodule_6 y

end Push

section MvPolynomialEvalCondition_5

variable {Γ : Type} [Fintype Γ]

theorem eqvGt_6 (θ : ℝ≥0) (y : FamImpl w Γ) : Eqv fun X => aevalEqRange w.A.toGaussianGeometry θ (y.Y X) := by
  intro g X hX
  simp only
  rw [monoSubsetUnionRightEq g ((y.fix X hX).impMono hX.1) θ, y.eqv g X hX]

theorem valueEqZero_662 (θ : ℝ≥0) (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    (aevalEqRange w.A.toGaussianGeometry θ (y.Y X)).firstMoment = 0 := by
  unfold ResidueGeometry.aevalEqRange
  split_ifs with h
  · have hn : (negCoordinateFiltration w.A.toGaussianGeometry h.choose).firstMoment = 0 :=
      (w.A.toGaussianGeometry.normIdentity (ArithmeticProofFramework.ResidueGeometry.submoduleCondition h.choose)).1
    refine MatrixTranslateIsSymmPhaseCases.valueEqZero_100 _ ?_
    rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, y.mean X hX, hn, mul_zero, add_zero]
  · exact y.mean X hX

theorem submoduleMatrix_150 (θ : ℝ≥0) (y : FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    IsFixedByStabilizer X (aevalEqRange w.A.toGaussianGeometry θ (y.Y X)) :=
  submoduleMatrix_35 hX.1 (y.fix X hX) θ

def univCard (θ : ℝ≥0) (y : FamImpl w Γ) : FamImpl w Γ where
  Y X := aevalEqRange w.A.toGaussianGeometry θ (y.Y X)
  eqv := eqvGt_6 θ y
  mean := valueEqZero_662 θ y
  fix := submoduleMatrix_150 θ y

end MvPolynomialEvalCondition_5

end FamilyOperations
end ArtinLSeries
