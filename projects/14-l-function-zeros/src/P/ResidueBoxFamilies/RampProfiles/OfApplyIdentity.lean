module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem matrixInProof_404 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (θ : ℝ≥0) : (matrixInProof_146 P θ).SubringLamCondition m k₀ k₁ := by
  obtain ⟨hanti, hle, hzeroImpl, hsupp⟩ := hP
  refine ⟨fun k i j hij => min_le_min_right _ (hanti k hij), fun j k => (min_le_left _ _).trans (hle j k),
    fun j k hj => by simp [matrixInProof_146, hzeroImpl j k hj], fun j k hNeInProof => hsupp j k ?_⟩
  intro h0
  apply hNeInProof
  simp [matrixInProof_146, h0]

theorem matrixInProof_324 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (θ : ℝ≥0) : (matrixInProof_111 P θ).SubringLamCondition m k₀ k₁ := by
  obtain ⟨hanti, hle, hzeroImpl, hsupp⟩ := hP
  refine ⟨fun k i j hij => tsub_le_tsub_right (hanti k hij) _, fun j k => tsub_le_self.trans (hle j k),
    fun j k hj => by simp [matrixInProof_111, hzeroImpl j k hj], fun j k hNeInProof => hsupp j k ?_⟩
  intro h0
  apply hNeInProof
  simp [matrixInProof_111, h0]

theorem ofApplyEqMin (P : MatrixInProof) (θ : ℝ≥0) (h η : ℝ) :
    (matrixInProof_146 P θ).of_applyInProof h η = fun j μ => min (P.of_applyInProof h η j μ) θ := by
  funext j μ
  unfold MatrixInProof.of_applyInProof matrixInProof_146
  split_ifs <;> simp

theorem ofApplyIdentity_3 (P : MatrixInProof) (θ : ℝ≥0) (h η : ℝ) :
    (matrixInProof_111 P θ).of_applyInProof h η = fun j μ => P.of_applyInProof h η j μ - θ := by
  funext j μ
  unfold MatrixInProof.of_applyInProof matrixInProof_111
  split_ifs <;> simp

end ArtinLSeries.RampProfiles.PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory
