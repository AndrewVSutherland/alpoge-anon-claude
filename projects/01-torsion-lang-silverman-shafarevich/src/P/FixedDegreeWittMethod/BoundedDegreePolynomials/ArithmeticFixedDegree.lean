import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

theorem arithmeticFixedDegree_14 : BoundedDegreeValuationIdentity := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs htrImpl hra hl hi hend hcol hSphereMembership
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (htrImpl j f q)
  · rcases o with _ | j
    · exact hF _ _ (hend f)
    · exact hF _ _ (hSphereMembership j f)

end Arithmetic.FixedDegree
