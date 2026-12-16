module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.PointRange
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralPushCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

theorem hdenseHaveI : GroupConditionCondition_2 := by
  intro hD hAnalyticAtLeMax
  refine pointAddSubgroup _ ?_ hAnalyticAtLeMax
  intro k _ _ r ι ρ hρ ω G hS hClosureMembership hΛ E K _ _ _ _ _ _ _ o ξ hIn hadj Γ hΓ hdenseImpl
  haveI : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  obtain ⟨F, hF, hHll⟩ := pointRange k r ι ρ hρ ω G E Γ hΓ
  refine hD k r ι ρ hρ ω G hS hClosureMembership hΛ E K o ξ hIn hadj F hF fun q hq => ?_
  obtain ⟨γ, hγ, x, hx, hxq, hx'⟩ := hdenseImpl q hq
  have hxo : x o = 1 := by
    have := hx' (X o - 1) (by simp [hIn.2.1])
    simpa [sub_eq_zero] using this
  exact ⟨x, hHll γ hγ x o hx hxo, hxq, hx'⟩

end Corollaries.LogCotangent
