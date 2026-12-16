import P.TranscendenceValuations.ProjectiveEndomorphisms.Small
import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction
import P.TranscendenceValuations.MordellLangCurves.AffineHeight
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.C
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.PolynomialElimination
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (affineHeightImpl)
open Fintype (card)
noncomputable section

abbrev SubringMvPolynomialCarrier (γ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → Prop
abbrev subringInProof_4 (γ τ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → MvPolynomial τ Ω
def EqvAddSubmonoidCondition {γ : Type} (g : ℕ) (P : SubringMvPolynomialCarrier γ) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ g ∧ (∀ i, Bounded g (Y i)) ∧ ∀ (Ω : Type) [Field Ω] (c : γ → Ω), P Ω c ↔ AevalElimCondition Y c
def valuationSubringInProof {γ τ : Type} (g : ℕ) (p : subringInProof_4 γ τ) : Prop := ∃ R : MvPolynomial (τ ⊕ γ) ℤ, Bounded g R ∧
  ∀ (Ω : Type) [Field Ω] (c : γ → Ω), p Ω c = aeval (Sum.elim X fun j => C (c j)) R
def vEqZero {Ω : Type} [Field Ω] {N e : ℕ} (c : (Fin (N + 1) → Fin (e + 1)) → Ω) : MvPolynomial (Fin (N + 1)) Ω :=
  ∑ μ, c μ • ProjectiveDynamics.aevalEqZero Ω N e μ

structure MonoSubringValuationSubringData : Prop where
  mono : ∀ {γ τ g g'} {p : subringInProof_4 γ τ}, g ≤ g' → valuationSubringInProof g p → valuationSubringInProof g' p
  var : ∀ {γ τ} (t : τ), valuationSubringInProof (γ := γ) 1 fun _ _ _ => X t
  par : ∀ {γ τ} (j : γ), valuationSubringInProof (τ := τ) 1 fun _ _ c => C (c j)
  one : ∀ {γ τ}, valuationSubringInProof (γ := γ) (τ := τ) 0 fun _ _ _ => 1
  sub : ∀ {γ τ g} {p q : subringInProof_4 γ τ}, valuationSubringInProof g p → valuationSubringInProof g q → valuationSubringInProof (g + 1) fun Ω _ c => p Ω c - q Ω c
  mul : ∀ {γ τ g g'} {p q : subringInProof_4 γ τ}, valuationSubringInProof g p → valuationSubringInProof g' q → valuationSubringInProof (g + g') fun Ω _ c => p Ω c * q Ω c
  pow : ∀ {γ τ g} {p : subringInProof_4 γ τ} (k : ℕ), valuationSubringInProof g p → valuationSubringInProof (k * g) fun Ω _ c => p Ω c ^ k
  sum : ∀ {γ τ ι : Type} [Fintype ι] {g} {p : ι → subringInProof_4 γ τ}, (∀ i, valuationSubringInProof g (p i)) → valuationSubringInProof (g + card ι) fun Ω _ c => ∑ i, p i Ω c
  det : ∀ {γ τ ι : Type} [Fintype ι] [DecidableEq ι] {g} {p : ι → ι → subringInProof_4 γ τ}, (∀ i j, valuationSubringInProof g (p i j)) →
    valuationSubringInProof (card ι * (g + card ι)) fun Ω _ c => (Matrix.of fun i j => p i j Ω c).det
  bind : ∀ {γ τ τ' g g'} {p : subringInProof_4 γ τ} {q : τ → subringInProof_4 γ τ'}, valuationSubringInProof g p → (∀ t, valuationSubringInProof g' (q t)) →
    valuationSubringInProof (g * (g' + 2)) fun Ω _ c => bind₁ (fun t => q t Ω c) (p Ω c)
  vEqZero : ∀ {γ N e} (j : (Fin (N + 1) → Fin (e + 1)) → γ), valuationSubringInProof ((e + 2) ^ (N + 2)) fun _ _ c => vEqZero (c ∘ j)
structure MatrixDetCondition_4 : Prop where
  mono : ∀ {γ g g'} {P : SubringMvPolynomialCarrier γ}, g ≤ g' → EqvAddSubmonoidCondition g P → EqvAddSubmonoidCondition g' P
  iff : ∀ {γ g} {P Q : SubringMvPolynomialCarrier γ}, (∀ (Ω : Type) [Field Ω] c, P Ω c ↔ Q Ω c) → EqvAddSubmonoidCondition g P → EqvAddSubmonoidCondition g Q
  zero : ∀ {γ τ g} {p : subringInProof_4 γ τ}, valuationSubringInProof g p → EqvAddSubmonoidCondition g fun Ω _ c => p Ω c = 0
  ne : ∀ {γ τ : Type} [Fintype τ] {g} {p : subringInProof_4 γ τ}, valuationSubringInProof g p → EqvAddSubmonoidCondition (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0
  and : ∀ {γ g g'} {P Q : SubringMvPolynomialCarrier γ}, EqvAddSubmonoidCondition g P → EqvAddSubmonoidCondition g' Q → EqvAddSubmonoidCondition (g + g') fun Ω _ c => P Ω c ∧ Q Ω c
  all : ∀ {γ ι : Type} [Fintype ι] {g} {P : ι → SubringMvPolynomialCarrier γ}, (∀ i, EqvAddSubmonoidCondition g (P i)) → EqvAddSubmonoidCondition (card ι * g) fun Ω _ c => ∀ i, P i Ω c
  ex : ∀ {γ ι : Type} [Fintype ι] {g} {P : SubringMvPolynomialCarrier (γ ⊕ ι)}, EqvAddSubmonoidCondition g P → EqvAddSubmonoidCondition (g + card ι) fun Ω _ c => ∃ y, P Ω (Sum.elim c y)
  supportEqAlgebraMap : ∀ {γ γ' g} {P : SubringMvPolynomialCarrier γ} (j : γ → γ'), EqvAddSubmonoidCondition g P → EqvAddSubmonoidCondition g fun Ω _ c => P Ω (c ∘ j)
def ContainsSpecialLinearCardCondition_2 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : SubringMvPolynomialCarrier (Option γ)) (c : γ → AlgebraicClosureCarrier) (H : ℝ), card γ ≤ g → EqvAddSubmonoidCondition g P → 1 ≤ H →
  (∀ j, affineHeightImpl ![1, c j] ≤ H) → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra AlgebraicClosureCarrier Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap AlgebraicClosureCarrier Ω (c j)) → IsAlgebraic AlgebraicClosureCarrier a) →
  ∃ s : Finset AlgebraicClosureCarrier, s.card ≤ T 6 g ∧ (∀ a ∈ s, affineHeightImpl ![1, a] ≤ (T 6 g : ℕ) * H) ∧ ∀ a, P AlgebraicClosureCarrier (fun o => o.elim a c) → a ∈ s
def SubringNumberFieldCondition : Prop := ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (g : ℕ) (P : SubringMvPolynomialCarrier (γ ⊕ ι)) (E : SubringMvPolynomialCarrier (ι ⊕ ι)) (c : γ → AlgebraicClosureCarrier) (H : ℝ),
  card γ + card ι ≤ g → EqvAddSubmonoidCondition g P → EqvAddSubmonoidCondition g E → 1 ≤ H → (∀ j, affineHeightImpl ![1, c j] ≤ H) →
  (∀ (Ω : Type) [Field Ω], Equivalence fun x y => E Ω (Sum.elim x y)) →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra AlgebraicClosureCarrier Ω] (x : ι → Ω), P Ω (Sum.elim (algebraMap AlgebraicClosureCarrier Ω ∘ c) x) →
    ∃ y : ι → AlgebraicClosureCarrier, E Ω (Sum.elim x (algebraMap AlgebraicClosureCarrier Ω ∘ y))) →
  ∀ x, P AlgebraicClosureCarrier (Sum.elim c x) → ∃ y, E AlgebraicClosureCarrier (Sum.elim x y) ∧ ∀ i, affineHeightImpl ![1, y i] ≤ (T 20 g : ℕ) * H
def NumberFieldCardCondition_11 : Prop := ∀ (γ ι K : Type) [Fintype γ] [Fintype ι] [Field K] [NumberField K] (g : ℕ) (P : SubringMvPolynomialCarrier (γ ⊕ ι)) (c : γ → K)
  (σ : K →+* AlgebraicClosureCarrier) (x : ι → AlgebraicClosureCarrier), card ι ≤ g → EqvAddSubmonoidCondition g P → P AlgebraicClosureCarrier (Sum.elim (σ ∘ c) x) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra K E) (y : ι → E), Module.finrank K E ≤ T 8 g ∧ P E (Sum.elim (algebraMap K E ∘ c) y)

end
end EffectiveElimination.C
