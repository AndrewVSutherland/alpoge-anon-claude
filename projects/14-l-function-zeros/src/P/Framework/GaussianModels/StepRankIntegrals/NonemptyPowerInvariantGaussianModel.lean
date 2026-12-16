module

public import P.Framework.GaussianModels.CentralLimitModels.DoubleModel
public import P.Framework.GaussianModels.CentralLimitModels.ExistsUltrafilterFilter

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem RepresentedGaussianModel.nonempty_powerInvariantGaussianModel (P : RepresentedGaussianModel) : Nonempty PowerInvariantGaussianModel := by
  obtain ⟨W, hW, comapBoundZeroLeOneLe⟩ := existsUltrafilterFilter
  have h := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.existsMatrixModel W (hyperfilter ℕ)
  obtain ⟨M, F, r, gen⟩ := (hl.uniformMordellCountSharpIffRoot h hW).idealBound_2 aevalIffImpMap
  obtain ⟨hAddEqFromBlocks, hAddIdentity_32⟩ := comapBoundZeroLeOneLe P _ J Δ h hl
  exact ⟨⟨⟨J, Δ, M, F, hl.uniformMordellCountSharpIffRoot h hW, r, gen, hl.inlMemInr h hW r, hl.add h hW r, hl.lift h hW r,
    hl.distIdentity_24 h hW r⟩, hl.subEqSubmoduleSystem h hW r, hAddEqFromBlocks, hAddIdentity_32⟩⟩
end ArithmeticProofFramework
