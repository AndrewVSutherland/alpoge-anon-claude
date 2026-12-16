import P.EffectiveVojtaInequality.FunctionFieldDerivations.SubmoduleMatrixCoreCondition

noncomputable section
namespace Arithmetic.Variants.BelowCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (SubmoduleDenCondition)

def CardNumberFieldCondition_3 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, varLocalHeight (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * cfInProof_2 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + 20 * (Fintype.card μ + 1) * cfInProof_2 F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w

def PrimeDenCondition : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : ArithmeticCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → SubmoduleDenCondition p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : ArithmeticCarrier_2 α β μ → WittVectorSubfieldCarrier p,
      SubmoduleSubfieldSubfieldCondition p n 3 k' x (mvPolynomialInProof_28 den num e E mon) (inrInl_5 u) (arithmeticAllDegreesForm_11 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def cardMax (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊

def CardNumberFieldCondition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), cfInProof_2 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ cardMax ζ φ A C * J) ∧ ν ≤ cardMax ζ φ A C * J ∧
      ν' ≤ cardMax ζ φ A C * J ∧ U ≠ 0 ∧ varLocalHeight U ≤ cardMax ζ φ A C * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ cardMax ζ φ A C * cfInProof_2 F ∧ varLocalHeight μ ≤ cardMax ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infinitePlaceMult_2 β a b / finrank ℚ F ≤ normFinrank U + cardMax ζ φ A C * cfInProof_2 F

def EffectiveFormLiftCondition_5 : Prop := NumberFieldTraceCondition_2 → NumberFieldInfinitePlaceCondition → CardNumberFieldCondition_3
def EffectiveFormLiftCondition_6 : Prop := BallEtaleSizedIteratesData → PrimeDenCondition
def EffectiveFormLiftCondition_2 : Prop := NumberFieldInfinitePlaceCondition_5 → NumberFieldCardCondition_10 → NumberFieldUnivCondition → CardNumberFieldCondition

end Arithmetic.Variants.BelowCondition
