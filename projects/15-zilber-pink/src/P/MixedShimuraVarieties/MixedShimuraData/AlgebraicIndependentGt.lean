import P.MixedShimuraVarieties.MixedShimuraData.ArithX
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura SubmoduleFinAttributeCandData OptimalSubvarieties

theorem algebraicIndependentGt : ClsConditionCondition_2 := by
  intro co pMemIdeal wz ar em finsuppAntidiagIffDegree _ _ rangeLeStar S sp algebraicIndependentElim g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (wz S g) (ar S g)) (em S g)) (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (finsuppAntidiagIffDegree g) (rangeLeStar g)) (PrimesPminLogPminData.depGt (sp g) (algebraicIndependentElim g)))) ?_
  rintro M M0 ⟨⟨⟨wz, ar⟩, em⟩, ⟨finsuppAntidiagIffDegree, rangeLeStar⟩, sp, algebraicIndependentElim⟩ r 𝔲 𝒟 h3 B
  have f : ∀ a : toLexInProof g M, Nonempty (AddSubgroupDiffDifferentiableData S a) := fun a => by
    have b := ((S.C a.B.D).base M M0 h3).1
    obtain ⟨𝒯, m⟩ := (finsuppAntidiagIffDegree a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
    obtain ⟨ζ, z, s⟩ := sp a.r a.𝔲 a.𝒟 h3 a.B
    exact ⟨⟨𝒯, ζ, m, s, z, rangeLeStar a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, algebraicIndependentElim a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
  exact pMemIdeal _ (fun a => (f a).some.aevalIdentity_2) ⟨r, 𝔲, 𝒟, B⟩ (co _ _ fun a => ⟨wz h3 _ a, ar h3 _ a⟩) (em h3 _ _)
end MixedShimura
