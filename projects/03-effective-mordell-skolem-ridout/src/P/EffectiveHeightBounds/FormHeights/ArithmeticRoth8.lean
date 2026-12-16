module
public import P.EffectiveHeightBounds.FormHeights.NumberFieldLinearIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def consSingle {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin (n + 1) → F :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons (α i) (-Pi.single i 1)

def consRound {F : Type} [Field F] {n : ℕ} (σ : F →+* ℝ) (α : Fin n → F) (q : ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons q fun i => round ((q : ℝ) * σ (α i))

def NumberFieldLinearIndependent_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ),
    LinearIndependent F (fun i => consSingle α (id i)) ∧ listHeightLog_2 (consSingle α) ≤ formHeightLog α ∧
      ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α (id i) j) *
          (consRound σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, roundInProof (q * σ (α i))

def NumberFieldConsRoundCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ), q ≠ 0 →
    arithmeticRoth_4 (consRound σ α q) ≤ 2 * Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) * |(q : ℝ)|

def NumberFieldLinearIndependent_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 → ∀ i,
      Real.exp (-((Module.finrank ℚ F : ℝ) * (formHeight α + Real.log (2 * arithmeticRoth_4 (consRound σ α q))))) ≤
        roundInProof (q * σ (α i))

def NumberFieldLinearIndependent_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
    ∀ y : Fin (n + 1) → ℤ, y ≠ 0 → y ⬝ᵥ consRound σ α q = 0 →
      Real.log |(q : ℝ)| ≤ Real.log ((n : ℝ) + 1) + Real.log (arithmeticRoth_4 y) +
        (Module.finrank ℚ F : ℝ) * (formHeight α + Real.log (((n : ℝ) + 1) * arithmeticRoth_4 y))

def arithmeticRoth_47 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (1 + d) + n * d * (3 + d + ((n + 1) + A (n + 1) (n + 1) d (2 * t + 1) +
    d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1))))

end Arithmetic.Roth.Subspace
