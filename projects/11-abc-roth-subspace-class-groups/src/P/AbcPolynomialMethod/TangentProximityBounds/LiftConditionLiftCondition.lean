import P.AbcPolynomialMethod.TangentProximityBounds.FintypeComputable
import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent

noncomputable section

namespace ExplicitBounds.EffectiveFormSteps.PrimeCharPCondition

open _root_.AbcStatement NumberField MvPolynomial Module

def MvPolynomialCardCondition_54 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : FintypeMvPolynomialFintypeData σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Arithmetic.V.EffectiveForm.Bounded g (ρ i)) → S.CardEqnCondition g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Arithmetic.V.EffectiveForm.TangentImpl ρ x v →
        S.ArithmeticEffectiveFormCondition_9 c (x ∘ .inl) →
        InfinitePlaceFinitePlaceCondition_6 g x v → G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
          Arithmetic.V.EffectiveForm.Exceptional (G g) (x ∘ .inl) ∨
            ∃ (S' : FintypeMvPolynomialFintypeData σ) (c' : S'.γ → F), S'.CardEqnCondition (G g) ∧
            S'.ArithmeticEffectiveFormCondition_9 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def ArithmeticEffectiveFormCondition_37 : Prop :=
  ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G' → Arithmetic.V.EffectiveForm.NumberFieldCardCondition_2 G → PrimeSubmoduleCondition_4 G → MvPolynomialCardCondition_54 G'

def LiftConditionLiftCondition : Prop :=
  ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G' → MvPolynomialCardCondition_54 G → MvPolynomialCardCondition_49 G'

theorem stepFinal (bGt : Arithmetic.V.EffectiveForm.ValuationConditionJumpCondition) (level : ArithmeticEffectiveFormCondition_37)
    (final : LiftConditionLiftCondition) :
    ArithmeticEffectiveFormCondition_20 :=
  fun G _ h next step => final _ _ ((bGt G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end ExplicitBounds.EffectiveFormSteps.PrimeCharPCondition
