import P.TranscendenceValuations.ConstructibleSets.UnpairAtTop
import P.TranscendenceValuations.ConstructibleSets.QuotientAevalXLeftApply
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.DomTendstoAtTopMonoTheory
open MvPolynomial Filter ErgodicHeights.A

theorem constantZeroDom (neBotIffMemIff : IdealValuationSubringCondition_2) (dom : IsAlgClosedDenCondition) (integralIdentity : ValuationSubringContainsSpecial) : EffectiveDefinability.IdealValuationSubringCondition_4 := by
  intro ι _ p Z h zp hZImpl
  obtain ⟨r, π, v, l, i⟩ := valuationEqOne_4 h
  obtain ⟨B, constantZeroImpl, hB⟩ := tIdentity_13 neBotIffMemIff dom h i hZImpl
  obtain ⟨a, e, h1, h2⟩ := totalDegreeLeAeval integralIdentity v
  have z : ∀ x ∈ Z, ∀ g ∈ p, eval x g = 0 := fun x q g o => zp q o
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop a, eventually_ge_atTop e, eventually_ge_atTop B.totalDegree] with b b1Impl b2Impl b3Impl b4Impl
  refine ⟨r, b1Impl, a, b2Impl, ⟨π, B, l, constantZeroImpl, b4Impl, hB⟩, fun π' l' => ?_, fun A dA => or_iff_not_imp_left.2 fun n π' l' => ?_⟩
  · obtain ⟨C, C0, modularFormDiscriminant_2, q⟩ := h1 π' l'
    exact ⟨C, C0, modularFormDiscriminant_2, fun x o => (valuationBound_4 π' C x).symm.trans (z x o _ q)⟩
  · obtain ⟨C, C0, modularFormDiscriminant_2, Q, q⟩ := h2 A (fun o => n fun x u => z x u A o) dA π' l'
    refine ⟨C, C0, modularFormDiscriminant_2.trans b3Impl, fun x o => ?_⟩
    have := z x o.1 _ q
    rwa [map_sub, map_mul, o.2, zero_mul, zero_sub, neg_eq_zero, valuationBound_4] at this

end EffectiveDefinability.DomTendstoAtTopMonoTheory
