import P.CurvesOverFunctionFields.CurveUltraproducts.Frames
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.Parshin.UnivFilterCondition.EventuallyNotHuniqTheory

open FunctionFieldCurves Filter

theorem valuationIdentityEqZero_28 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (hC : CardInjectiveSupportMonomialPrimes)
    (Q : PlaceImpl k F) {a : F} (ha : a ≠ 0) (h1 : a ∈ Q.R) (h2 : a⁻¹ ∈ Q.R) : Q.valuationIdentity a = 0 := by
  rw [hC.placeCondition_2 k F, Q.valuationIdentityIff ha] at h1
  rw [hC.placeCondition_2 k F, Q.valuationIdentityIff (inv_ne_zero ha), Q.orderIdentity hC.unfoldVAdd ha] at h2
  omega

theorem valuationIdentityEqZero_31 {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [∀ i, IrreducibleSubmoduleCondition k (F i)]
    {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hC : CardInjectiveSupportMonomialPrimes) (hL : subfieldInProof_3 U φ Φ) {Q : ∀ i, PlaceImpl k (F i)}
    (hF : LeadInlCarrier U Φ Q) (f : F₀) : ∀ᶠ i in U, (Q i).valuationIdentity (Φ i f) = 0 := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.aevalIff] with i hi
    rw [hf, hi, PlaceImpl.valuationEqWithZero]
  · filter_upwards [hF f, hF f⁻¹, hL.hom.fderivIdentity f, hL.hom.lamNeZero hf] with i h1 h2 h3 h4
    rw [h3] at h2
    exact valuationIdentityEqZero_28 hC (Q i) h4 h1 h2

end Arithmetic.Parshin.UnivFilterCondition.EventuallyNotHuniqTheory

namespace Arithmetic.Parshin.UnivFilterCondition

open FunctionFieldCurves Filter

theorem hSingHcoverAdm : ArithmeticConditionCondition_23 := by
  intro hC hCompInProof_12 hSing I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL
  have hcoverAdm := hCompInProof_12 I U k₀ F₀ k F φ Φ hL
  have hAddIdentity_10 := hSing I U k₀ F₀ k F φ Φ hL
  choose Q hT hP huniq using hAddIdentity_10
  have hordImpl : ∀ P f, ∀ᶠ i in U, (Q P i).valuationIdentity (Φ i f) = P.valuationIdentity f := fun P f => by
    filter_upwards [(hcoverAdm (Q P)).2 P (hT P) f, hP P] with i h h'
    rw [h.2.1, h', mul_one]
  have hallImpl : ∀ Q' : ∀ i, PlaceImpl k (F i), LeadInlCarrier U Φ Q' ∨ ∃ P, ∀ᶠ i in U, Q' i = Q P i := fun Q' => by
    rcases (hcoverAdm Q').1 with hF | ⟨P, hQ⟩
    · exact Or.inl hF
    · exact Or.inr ⟨P, huniq P Q' hQ⟩
  have : ∀ i, Nonempty (PlaceImpl k (F i)) := fun i => by
    have := hC.ratFunc_8 k (F i)
    infer_instance
  refine ⟨fun i P => Q P i, ⟨hordImpl, ?_, ?_, ?_, hallImpl, ?_⟩⟩
  · intro P n f
    filter_upwards [hordImpl P f, hL.hom.iffGIdentity f] with i ho hz
    simp only [PlaceImpl.oneLeFinrank, ho, hz]
  · intro P f
    filter_upwards [(hcoverAdm (Q P)).2 P (hT P) f] with i h
    exact h.2.2
  · intro P P' hNeInProof
    by_contra hc
    have he : ∀ᶠ i in U, Q P i = Q P' i := by
      filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
      exact not_not.mp hi
    apply hNeInProof
    apply PlaceImpl.pEqQ
    ext f
    rw [hT P f, hT P' f]
    constructor
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [← h2]
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [h2]
  · intro f
    refine filterUpwardsEpsilon U (fun i (Q' : PlaceImpl k (F i)) => Q'.valuationIdentity (Φ i f) ≠ 0 → ∃ P, P.valuationIdentity f ≠ 0 ∧ Q' = Q P i) ?_
    intro Q'
    rcases hallImpl Q' with hF | ⟨P, hQ⟩
    · filter_upwards [EventuallyNotHuniqTheory.valuationIdentityEqZero_31 hC hL hF f] with i hi h
      exact absurd hi h
    · by_cases hf : P.valuationIdentity f = 0
      · filter_upwards [hordImpl P f, hQ] with i h1 h2 h3
        rw [h2, h1] at h3
        exact absurd hf h3
      · filter_upwards [hQ] with i hi _
        exact ⟨P, hf, hi⟩

end Arithmetic.Parshin.UnivFilterCondition
