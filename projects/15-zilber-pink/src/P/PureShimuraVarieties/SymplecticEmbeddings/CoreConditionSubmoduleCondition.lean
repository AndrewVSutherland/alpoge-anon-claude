import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraN

set_option autoImplicit false
namespace PureShimura.SymplecticEmbeddings
open PureShimura.BinaryPolynomialImpl
def IsIntegralComapCondition : Prop := ∀ (r q : ℕ) (a : ℂ) (O : ValuationSubring ℂ), IsAlgebraic ℚ a → a ≠ 0 → ValuationSubringIdealCondition r a → q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → ∃ t : ℤ, O.valuation a = O.valuation (q : ℂ) ^ t
def CoreConditionSubmoduleCondition : Prop := ∀ (S : EvenAevalIdentityValuationData) (D : Dt) (g : ℕ) U ρ σ y u (τ : SiegelModularVarieties.Pt g) v, Real D U ρ y τ → (S.C D).SrcTgtCoreConditionToRData σ y y u →
  SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v → SiegelModularVarieties.CoreCondition 3 (v 3) 1 → InsertUnionCondition U ρ u v
end PureShimura.SymplecticEmbeddings
