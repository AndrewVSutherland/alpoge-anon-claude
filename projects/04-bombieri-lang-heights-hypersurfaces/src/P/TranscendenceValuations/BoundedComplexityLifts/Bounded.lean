module
public import Mathlib

@[expose] public section

noncomputable section
namespace EffectiveEliminationInputs.EffectiveForm
open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def NatDegreeBoundedDegreeCondition (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded g (q.coeff k)

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def MvPolynomialBoundedDegreeCondition : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → Bounded g P → Bounded g' P) ∧ Bounded g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, Bounded 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → Bounded g (C m : MvPolynomial σ ℤ)) ∧ (Bounded g P → Bounded g (-P)) ∧
  (Bounded g P → Bounded g Q → Bounded (g + 1) (P + Q)) ∧ (Bounded g P → Bounded g' Q → Bounded (g + g') (P * Q)) ∧
  (Bounded g P → ∀ k, Bounded (k * g) (P ^ k)) ∧ (Bounded g P → ∀ i, Bounded (2 * g) (pderiv i P)) ∧
  (Bounded g P → ∀ f : σ → τ, Bounded g (rename f P)) ∧ (Bounded g P → P.support.card ≤ 2 ^ g) ∧
  (Bounded g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, Bounded g' (f i)) → Bounded (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded g (f i)) →
    Bounded (g + s.card) (∑ i ∈ s, f i) ∧ Bounded (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, Bounded g (M i j)) →
    Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, Bounded g R → ∀ a, Bounded g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, Bounded g R → NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) → Bounded (2 * g + 1) R

end EffectiveEliminationInputs.EffectiveForm
