import P.NumberFieldAbc.DenominatorBounds.EffectiveFormLemmas

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.LangImpl
open AbcStatement NumberField Height MvPolynomial Module

variable (G : ℕ → ℕ)

def NumberFieldPolynomialCondition : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ]
    (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), NatDegreeBoundedDegreeCondition g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def LangCondition : Prop := ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → NumberFieldPolynomialCondition G'

end Arithmetic.V.EffectiveForm.LangImpl
