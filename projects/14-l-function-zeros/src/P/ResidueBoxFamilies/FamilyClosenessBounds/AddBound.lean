module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
public import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem addBound_442 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R D o : ℝ} (h : RationalPointInProof y R D o)
    (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : radius (y.Y X) ≤ R + o := by
  obtain ⟨u, hu, hd⟩ := h X hX
  have h1 : radius u ≤ R := ExpectSumCommExpectConstTheory.rBound_6 w.A.mass (MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hu) hu.range
  have h2 := ResidueFamilyEstimates.LeSqrtPowLePowIffLeftTheory.distBound_74 (y.Y X) u
  rw [dist_comm] at h2
  linarith

end ArtinLSeries.CutOutInWeightImpl.PermCondition
