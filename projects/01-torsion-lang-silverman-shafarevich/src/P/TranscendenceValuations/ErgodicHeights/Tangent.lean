import P.TranscendenceValuations.ErgodicHeights.Height

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting
open MvPolynomial
variable {N d : ℕ}

def MvPolynomialIsHomogeneousAlgebraic.submoduleInProof_22 (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop := ∃ a b : ℕ, a < b ∧ f.eNNRealIdentity^[b] '' Y = f.eNNRealIdentity^[a] '' Y
def tangentImpl (Y : Set (Fin (N + 1) → ℂ)) (x : Fin (N + 1) → ℂ) : Set (Fin (N + 1) → ℂ) :=
  {v | ∀ P : MvPolynomial (Fin (N + 1)) ℂ, (∀ y ∈ Y, eval y P = 0) → ∑ i, eval x (pderiv i P) * v i = 0}
def MvPolynomialIsHomogeneousAlgebraic.bijectiveFderiv (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Set (Fin (N + 1) → ℂ) :=
  {x | ∃ a b : ℕ, a < b ∧ (∃ c : ℂ, f.eNNRealIdentity^[b] x = c • f.eNNRealIdentity^[a] x) ∧ Function.Bijective (fderiv ℂ f.eNNRealIdentity^[b] x) ∧
    fderiv ℂ f.eNNRealIdentity^[b] x '' tangentImpl Y x = fderiv ℂ f.eNNRealIdentity^[a] x '' tangentImpl Y x}
def BijectiveFderivSubmoduleCondition : Prop := ∀ (N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d), 2 ≤ d → ∀ Y, IrredInlCondition Y →
  (MvPolynomialEvalCondition_8 (f.bijectiveFderiv Y) Y ↔ f.submoduleInProof_22 Y ∧ ∀ n, ∃ x ∈ Y, Function.Bijective (fderiv ℂ f.eNNRealIdentity^[n] x))
def MvPolynomialIsHomogeneousAlgebraic.HomogeneousElimCondition (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M (d ^ j)) (B : Set (Fin (M + 1) → ℂ)) (H : HomogeneousImpl θ B) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ IrredElimCondition Γ ∧ (∀ p ∈ Γ, Sum.elim (f.eNNRealIdentity^[j] (p ∘ Sum.inl)) (θ.eNNRealIdentity (p ∘ Sum.inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧
    dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧ f.eNNRealIdentity^[n] '' Y ⊆ (· ∘ Sum.inl) '' Γ ∧ ∀ m > 0, ∀ c : ℂ, H.φ ^ m ≠ c • 1
def SubmoduleCondition_12 : Prop := ∀ (N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d), 2 ≤ d → ∀ Y, IrredInlCondition Y → MvPolynomialEvalCondition_8 f.cardLeFinrank Y → f.submoduleInProof_22 Y ∨ f.HomogeneousElimCondition Y

end DynamicalSetting
