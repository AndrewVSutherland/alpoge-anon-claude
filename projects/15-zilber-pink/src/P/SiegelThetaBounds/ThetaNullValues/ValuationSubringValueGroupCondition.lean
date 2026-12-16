import P.SiegelThetaBounds.ThetaNullValues.OddIsLeft
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl)

def ValuationSubringValueGroupCondition : Prop := ∃ e : ℕ, ∀ g r M (c₀ : toLexInProof g M), 64 ∣ M → 0 < M → ∀ T ∈ detEqUniv g r, ∀ (O : ValuationSubring ℂ)
  (B : O.ValueGroup), OptimalSubvarieties.co M T (none, c₀) ≠ 0 → O.valuation 2 = 1 → 1 ≤ B → (∀ c, F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c ∈ O) →
  (∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (L n : ℕ) (a : LtImpl (g + r)), 0 < L →
  ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n → O.valuation (mulNotMemNonunits L c₀ T a) ≤ B ^ (e * (n ^ 2 + 1))
end OptimalSubvarieties.ThetaGaloisOrbits
