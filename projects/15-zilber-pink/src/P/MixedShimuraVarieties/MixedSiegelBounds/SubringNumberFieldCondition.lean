import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.CutOutInWeight2
set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.L
open SiegelModularVarieties OptimalSubvarieties
open SiegelOptimalBounds (E)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht MvPolynomialAevalCondition closedBallMembership)
def SubringNumberFieldCondition_4 : Prop := ∀ g M, subringInProof 7 g M → ∀ r R, repEqTop g r M R → ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, MvPolynomialAevalCondition M T k y →
  ∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
end MixedSiegelBounds.L
