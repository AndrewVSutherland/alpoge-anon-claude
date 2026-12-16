import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis

set_option autoImplicit false
namespace SiegelOptimalBounds.Q
open MvPolynomial SiegelModularVarieties SiegelModularVarieties.IntegralClosureBounds

def ContainsSpecialLinearCardCondition_19 : Prop := ∀ (κ ι : Type) [Fintype κ] (S : κ → ℂ) (j : ι → κ) (R : ℕ), ContainsSpecialLinearImpl R → Fintype.card κ ≤ R →
  AlgebraicIndependent ℚ (S ∘ j) →
  (∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ submoduleInProof_10 P R (2 ^ R) ∧ aeval (fun o => S (o.elim i j)) P = 0) →
  ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, submoduleInProof_10 f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0) ∧
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0
def mvPolynomialAeval_10 : Prop := GaloisOrbitLemmas.SubringMvPolynomialCondition_3 → ContainsSpecialLinearCardCondition_19 → ValuationConditionSubringCondition

end SiegelOptimalBounds.Q
