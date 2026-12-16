module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm
open Fintype (card)

namespace ModelCondition

private theorem elimIdentity_43 {γ ι J S : Type} {α : J → Type} (c : γ → S) (u : ι → S) (w : (Σ j, α j) → S) (j : J) :
    Sum.elim c (Sum.elim u w) ∘ Sum.map id (Sum.map id (Sigma.mk j)) = Sum.elim c (Sum.elim u (w ∘ Sigma.mk j)) := by
  funext x
  rcases x with x | x | x <;> rfl

end ModelCondition

theorem hcardBoundedDegree_2 : CharZeroCondition_9 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro γ ι P b b' hb ⟨α, κ, hα, hκ, Y, hcard, hY, hP⟩
    exact ⟨α, κ, hα, hκ, Y, hcard.trans hb, fun i => MvPolynomialBoundedDegreeCondition.boundedDegree hb (hY i), hP⟩
  · rintro γ ι P Q b hPQ ⟨α, κ, hα, hκ, Y, hcard, hY, hP⟩
    exact ⟨α, κ, hα, hκ, Y, hcard, hY, fun S _ _ c u => (hPQ S c u).symm.trans (hP S c u)⟩
  · intro γ ι J _ P b h
    choose α κ hα hκ Y hcard hY hP using h
    refine ⟨Σ j, α j, Σ j, κ j, inferInstance, inferInstance,
      fun i => rename (Sum.map id (Sum.map id (Sigma.mk i.1))) (Y i.1 i.2), ?_, ?_, ?_⟩
    · rw [Fintype.card_sigma]
      calc ∑ j, card (α j) ≤ ∑ _j : J, b := Finset.sum_le_sum fun j _ => hcard j
        _ = card J * b := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ (card J + 1) * b := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · intro i
      exact MvPolynomialBoundedDegreeCondition.boundedDegree (Nat.le_mul_of_pos_left b (Nat.succ_pos _))
        (MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hY i.1 i.2) _)
    · intro S _ _ c u
      refine (forall_congr' fun j => hP j S c u).trans ⟨fun h => ?_, fun ⟨w, hw⟩ j => ?_⟩
      · choose w hw using h
        refine ⟨fun x => w x.1 x.2, fun i => ?_⟩
        rw [aeval_rename, ModelCondition.elimIdentity_43]
        exact hw i.1 i.2
      · refine ⟨w ∘ Sigma.mk j, fun i => ?_⟩
        have hi := hw ⟨j, i⟩
        rwa [aeval_rename, ModelCondition.elimIdentity_43] at hi

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
