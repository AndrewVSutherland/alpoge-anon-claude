module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.RBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.DiteEqRightIffIsRatTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ]

theorem submoduleLeAdd_2 {y : FamImpl w Γ} {R D o : ℝ} (hR : 0 ≤ R) (ho : 0 ≤ o) (h : RationalPointInProof y R D o) :
    submoduleInProof_46 y ≤ R + o := by
  classical
  by_cases hX : ∃ X : MixedSampleSpace → Γ, IsUniformLocal X
  · obtain ⟨X, hXLeExp⟩ := hX
    obtain ⟨y', hy', hd⟩ := h X hXLeExp
    have hn : radius y' ≤ R := rBound_17 w hR hy'
    have ht : radius (y.Y X) ≤ dist (y.Y X) y' + radius y' := dist_triangle _ _ _
    rw [submoduleIdentity_5 y X hXLeExp]
    rw [dist_comm] at hd
    linarith
  · have h0 : submoduleInProof_46 y = 0 := by
      unfold submoduleInProof_46
      exact dite_eq_right_iff.mpr fun h' => absurd h' hX
    rw [h0]
    linarith

end ArtinLSeries.RampProfiles.DiteEqRightIffIsRatTheory
