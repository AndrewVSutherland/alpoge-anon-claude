module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence
open Arithmetic.V.GrowthSteps
open Fintype (card)

theorem placeMulIdentity (equationInProof : DerivationPolynomialCondition) (hroots : PolynomialMvPolynomialCondition_22) (hspanImpl : ArithmeticVariantsCondition_49)
    (htan : ArithmeticVariantsCondition_42) (hint : ArithmeticVariantsCondition_47) : DenCondition_2 := by
  intro place mulIdentity_31 ext a G G' hstepImpl hdegImpl γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, hspImpl⟩ := hspanImpl mulIdentity_31 equationInProof γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place mulIdentity_31 ext equationInProof hroots a G G' hstepImpl hdegImpl γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, hspImpl, ?_⟩
  intro S' _ _ t' sumSubtypeAddSumSubtype _ hIdealEqBy_3 b
  exact ⟨htan mulIdentity_31 ext equationInProof hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' sumSubtypeAddSumSubtype hIdealEqBy_3,
    fun I y hI hvImpl l => (hq b).2 S' t' sumSubtypeAddSumSubtype hIdealEqBy_3 I y hI hvImpl l⟩

end Arithmetic.Variants.Toolkit.ParameterDependence
