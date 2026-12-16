module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.CutOutInWeight

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Core
open AbcStatement NumberField Height MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

def MvPolynomialAevalCondition_51 : Prop := ∀ (U T F : Type) [Field F] (c : U → F) (H : MvPolynomial (U ⊕ T) ℤ), H ≠ 0 →
  aeval (Sum.elim (fun j => C (c j)) X) H ≠ (0 : MvPolynomial T F) ∨
    ∃ h : MvPolynomial U ℤ, h ≠ 0 ∧ (∀ g, Bounded g H → Bounded g h) ∧ aeval c h = 0

def NumberFieldCardCondition_38 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MvPolynomialSmallAevalIsLeftData σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.CardNatAbsCondition g → S.RelativeInequalityAt c t →
  ∀ H : MvPolynomial (S.U ⊕ S.T) ℤ, Bounded g H → aeval (S.vEqAlgebraicIndependent c t) H = 0 →
    aeval (Sum.elim (fun j : S.U => C (c j)) X) H ≠ (0 : MvPolynomial S.T F) →
    ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T.card < S.T.card

def NumberFieldCardCondition_41 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MvPolynomialSmallAevalIsLeftData σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.CardNatAbsCondition g → S.RelativeInequalityAt c t →
  ∀ h : MvPolynomial S.U ℤ, h ≠ 0 → Bounded g h → aeval (fun j : S.U => c j) h = 0 →
    ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T = S.T ∧
      S'.U.card < S.U.card

def NumberFieldCardCondition_37 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MvPolynomialSmallAevalIsLeftData σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.CardNatAbsCondition g → S.RelativeInequalityAt c t →
  ∀ r : ℝ, (MvPolynomialAevalCondition_2 g r fun i : S.T => t i) → ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def CutOutInWeightLiftCondition_3 : Prop := PrimeCharPCondition.CutOutInWeightImpl → ∀ G G', Lift G G' → NumberFieldCardCondition_38 G'
def CutOutInWeightLiftCondition_2 : Prop := PrimeCharPCondition.CutOutInWeightImpl → ∀ G G', Lift G G' → NumberFieldCardCondition_41 G'
def CutOutInWeightLiftCondition : Prop := PrimeCharPCondition.CutOutInWeightImpl → ∀ G G', Lift G G' → NumberFieldCardCondition_37 G'

end Arithmetic.Variants.LogDerivativeLemmas.Core
