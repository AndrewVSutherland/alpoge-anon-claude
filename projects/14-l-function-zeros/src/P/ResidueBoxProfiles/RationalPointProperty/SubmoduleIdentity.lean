module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SmulBigOperatorsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ]

theorem submoduleIdentity_65 (c : ℝ≥0) (y : FamImpl w Γ) : submoduleInProof_46 (y.smul c) = c * submoduleInProof_46 y := by
  unfold submoduleInProof_46
  split_ifs with h
  · exact RadialMetricAction.valuationIdentity_3 c (y.Y h.choose)
  · simp

end ArtinLSeries.RampProfiles.SmulBigOperatorsTheory
