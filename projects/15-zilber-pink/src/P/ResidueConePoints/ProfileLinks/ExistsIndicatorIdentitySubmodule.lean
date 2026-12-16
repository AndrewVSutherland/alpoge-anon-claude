module
public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.IsDenseConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 DupNamespaceIsDenseTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)

theorem existsIndicatorIdentitySubmodule {e f : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e f)) :
    ∃ B : WeightedProjectiveModel p W.M, B.m = D.m ∧ ∀ γ (d : FpSpace p), IsBoundedWeight p γ → d ≠ 0 → IsSupportedBelow p 2 d →
      B.F γ d = D.weightedFiltration γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → MixedSampleSpace → ZMod p) α ω := by
  have hE : IsUniformLocal fun ω α => (![e, f] : Fin 2 → MixedSampleSpace → ZMod p) α ω := coordGt_2.2 he
  obtain ⟨evalFinrankIdentity, topInProof_63⟩ := IsUniformLocal.existsIndRangeIdentity hE
  obtain ⟨B, hm, hF, -⟩ := D.subringDistinct hE topInProof_63
  exact ⟨B, hm, hF⟩

end ZeroFreeHalfPlane.Cone.IsDenseConeTheory
