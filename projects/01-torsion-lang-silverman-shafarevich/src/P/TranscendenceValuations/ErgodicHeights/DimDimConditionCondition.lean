import P.TranscendenceValuations.ErgodicHeights.Height

set_option autoImplicit false
namespace DynamicalSetting
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}

def MvPolynomialIsHomogeneousAlgebraic.FamIsAlgebraicCondition (f : MvPolynomialIsHomogeneousAlgebraic k N d) : Prop := ∀ (j M : ℕ) (θ : MvPolynomialIsHomogeneousAlgebraic k M (d ^ j)) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)), 1 ≤ j → IrredElimCondition Γ →
  (∀ p ∈ Γ, Sum.elim (f.eNNRealIdentity^[j] (p ∘ Sum.inl)) (θ.eNNRealIdentity (p ∘ Sum.inr)) ∈ Γ) → (· ∘ Sum.inl) '' Γ = {x | x ≠ 0} → dim Γ = N + 2 →
    dim ((· ∘ Sum.inr) '' Γ) = 1 ∨ dim ((· ∘ Sum.inr) '' Γ) = N + 1
def MvPolynomialIsHomogeneousAlgebraic.MvPolynomialIsHomogeneousCondition_68 (f : MvPolynomialIsHomogeneousAlgebraic k N d) : Prop := ∀ h : MvPolynomial (Fin (N + 1)) k, h ≠ 0 → ∃ (n e : ℕ) (Q P P' : MvPolynomial (Fin (N + 1)) k),
  Q.IsHomogeneous e ∧ Irreducible Q ∧ Irreducible P ∧ Irreducible P' ∧ ¬ P ∣ h ∧ ¬ P' ∣ h ∧ P' ∣ (bind₁ f.F)^[n] Q ∧
    multiplicity P' ((bind₁ f.F)^[n] Q) < multiplicity P ((bind₁ f.F)^[n] Q)
def MvPolynomialIsHomogeneousAlgebraic.DimCondition_9 (f : MvPolynomialIsHomogeneousAlgebraic k N d) (Y : Set (Fin (N + 1) → k)) : Prop :=
  ∃ (a b : ℕ) (X : Set (Fin (N + 1) → k)), 1 ≤ b ∧ IrredInlCondition X ∧ dim X ≤ N ∧ f.eNNRealIdentity^[b] '' X = X ∧ f.eNNRealIdentity^[a] '' Y ⊆ X

def DimDimConditionCondition : Prop := ∀ (N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d), 2 ≤ d → f.FamIsAlgebraicCondition → f.MvPolynomialIsHomogeneousCondition_68 → ∀ Y, IrredInlCondition Y → dim Y ≤ N → MvPolynomialEvalCondition_8 f.cardLeFinrank Y → f.DimCondition_9 Y

end DynamicalSetting
