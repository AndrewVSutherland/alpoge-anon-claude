import P.NumberFieldAbc.DenominatorBounds.LogHeight
import P.NumberFieldAbc.DenominatorBounds.Model
import P.NumberFieldAbc.DenominatorBounds.QuotSpan
import P.AbcPolynomialMethod.WittCoordinatePolynomials.AevalConditionIsUnitCondition
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

section

noncomputable section
namespace Arithmetic.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.WittVectorMethod.Core (ModelInProof)

def CardBoundedDegreeCondition (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : ModelInProof γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded g 𝓜.dl ∧ NatDegreeBoundedDegreeCondition g 𝓜.W ∧
    (∀ f, NatDegreeBoundedDegreeCondition g (𝓜.el f)) ∧ ∀ β, Bounded g (𝓜.P β)

structure MvPolynomialSmallAevalIsLeftData (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] MvPolynomialSmallAevalIsLeftData.fintype

def MvPolynomialSmallAevalIsLeftData.CardNatAbsCondition {σ : Type} (S : MvPolynomialSmallAevalIsLeftData σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded g (S.H j)) ∧ ∀ i, Bounded g (S.R i)

def MvPolynomialSmallAevalIsLeftData.vEqAlgebraicIndependent {σ F : Type} (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def NumberFieldQuotOfSizeCondition (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

end Arithmetic.V.EffectiveForm
