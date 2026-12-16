module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCondition
open AbcStatement NumberField MvPolynomial Module

def CutOutInWeightImpl : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), AevalPderivCondition T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    AevalPderivCondition (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def GenElimCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MvPolynomialSmallAevalIsLeftData σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.CardNatAbsCondition g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), TangentImpl ρ x v → S.RelativeInequalityAt c (x ∘ .inl) → LogDiscrCondition g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def CutOutInWeightCondition_3 : Prop := CutOutInWeightImpl → LiftCardConditionCondition
def AbcStatementRelativeInequalityAt_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldCardCondition_2 G → MvPolynomialCardCondition_22 G → GenElimCondition G'
def LiftConditionLiftCondition : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → GenElimCondition G → MvPolynomialCardCondition_25 G'

theorem stepFinal (bGt : ValuationConditionJumpCondition) (level : AbcStatementRelativeInequalityAt_2) (final : LiftConditionLiftCondition) : ModelConditionCondition_8 :=
  fun G _ h next step => final _ _ ((bGt G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end Arithmetic.V.EffectiveForm.PrimeCharPCondition
