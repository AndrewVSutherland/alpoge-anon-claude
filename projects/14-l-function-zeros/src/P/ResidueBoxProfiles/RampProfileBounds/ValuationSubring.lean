module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.ProductApproximation.FamProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem oneBound_71 (β : ℝ) (r : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : artinLSeriesCutOutInWeight_4 β r l ≤ 1 := by
  unfold artinLSeriesCutOutInWeight_4
  refine div_le_one_of_le₀ ?_ (by positivity)
  unfold artinLSeriesCutOutInWeight_2
  exact_mod_cast (show artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight β r + 2 * r by omega)

theorem valuationSubringInProof_50 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q : ℕ} [NeZero q]
    {y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)} {S Λ e : ℝ} (hΛ : 0 ≤ Λ) (he : 0 ≤ e)
    (h : distLeAdd y S Λ e) :
    distLeAdd (valuationSubringInProof_9 (β := β) y) S ((artinLSeriesCutOutInWeight β r + 1) * Λ) ((artinLSeriesCutOutInWeight β r + 1) * e) := by
  have hl : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), distLeAdd (FamImpl.smul (artinLSeriesCutOutInWeight_4 β r l) y) S Λ e := fun l => by
    have ht : ((artinLSeriesCutOutInWeight_4 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast oneBound_71 β r l
    exact hXValueNonneg (smulInProof _ h) (mul_le_of_le_one_left hΛ ht) (mul_le_of_le_one_left he ht)
  have hp := famProductSubmodules hl
  push_cast at hp
  exact comapSubmodule_4 _ hp

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3
