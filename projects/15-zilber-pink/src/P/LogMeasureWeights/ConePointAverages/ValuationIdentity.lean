module
public import P.LogMeasureWeights.ConePointAverages.SubmoduleMatrix
public import P.PrimeDigitModels.WeightApproximation.SubmoduleMatrixCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem MatrixCondition_2.valuationIdentity_2 {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L')
    (hE : IsUniformLocal (pairVariables E₁ E₂)) : IsUniformLocal (pairVariables L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact LevelLift.zModGt_6 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end ZeroFreeHalfPlane.Cone.OnePointConeTheory
