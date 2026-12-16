module

public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2

@[expose] public section

namespace Corollaries.RationalDistanceSets

open Corollaries.IsSquareCosphericalTheory

variable {S T : Set (EuclideanSpace ℝ (Fin 2))}

private lemma encardEqAdd {k : ℕ∞} (hTS : T ⊆ S) (h : k < T.encard) :
    ∃ U ⊆ S, U ⊆ T ∧ U.encard = k + 1 := by
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  exact ⟨U, hUT.trans hTS, hUT, hU⟩

private lemma encardBound_19 (hTS : T ⊆ S)
    (hLogBound_36 : ∀ U ⊆ S, U.encard = 3 → ¬ Collinear ℝ U) (hT : Collinear ℝ T) : T.encard ≤ 2 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := encardEqAdd hTS h
  exact hLogBound_36 U hUS hU (hT.subset hUT)

private lemma encardBound_16 (hTS : T ⊆ S)
    (encardEuclideanGeometry : ∀ U ⊆ S, U.encard = 4 → ¬ EuclideanGeometry.Cospherical U)
    (hT : EuclideanGeometry.Cospherical T) : T.encard ≤ 3 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := encardEqAdd hTS h
  exact encardEuclideanGeometry U hUS hU (hT.subset hUT)

theorem leOrGtEncard : CorollariesCondition_167 := by
  intro N hN S hS hLogBound_36 encardEuclideanGeometry
  rcases le_or_gt S.encard N with h | h
  · exact h.trans (by exact_mod_cast Nat.le_add_right N 7)
  obtain ⟨T, hTS, hdiff, hT⟩ := hN S hS h
  have coefficientNormMvPolynomial : T.encard ≤ 3 := hT.elim
    (fun hc ↦ (encardBound_19 hTS hLogBound_36 hc).trans (by norm_num))
    (encardBound_16 hTS encardEuclideanGeometry)
  calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
    _ ≤ 4 + 3 := add_le_add hdiff coefficientNormMvPolynomial
    _ = (7 : ℕ) := by norm_num
    _ ≤ (N + 7 : ℕ) := by exact_mod_cast Nat.le_add_left 7 N

end Corollaries.RationalDistanceSets
