import P.NumberFieldAbc.DenominatorBounds.NumberFieldQuotOfSizeCondition
import P.NumberFieldAbc.DenominatorBounds.PolynomialMvPolynomialCondition
import P.NumberFieldAbc.DenominatorBounds.Dominates

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.MvPolynomialPolynomialRootClsData
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

structure SizedImpl (g : ℕ) (X : FieldCharZeroCharZeroContractionData) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize g y (c j)) ∧ (∀ l, AlgOfSize g y (w l)) ∧ ∀ i, AlgOfSize g y (X.T i)

variable (G : ℕ → ℕ)

end Arithmetic.V.EffectiveForm.Field
