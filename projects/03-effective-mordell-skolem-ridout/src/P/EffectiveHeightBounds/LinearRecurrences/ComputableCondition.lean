module
public import P.EffectiveHeightBounds.LinearRecurrences.NumberFieldPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldTorsionBoundCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L : ℕ, 0 < L ∧
    L ≤ torsionBound (Module.finrank ℚ K) ∧ ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1

def IsSimpleRecurrenceNumberField : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (β γ : Fin k → K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective β ∧ (∀ j, β j ≠ 0) ∧ IntermediateField.adjoin ℚ (Set.range β) = ⊤ ∧
      (∀ j, formHeightInProof (β j) ≤ H) ∧ formHeight β ≤ k * H ∧
      (∀ j, formHeightInProof (γ j) ≤ arithmeticRoth_44 k H) ∧ ∀ m, (u m : K) = ∑ j, γ j * β j ^ m

def NumberFieldInjectiveCondition_10 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k L hβ hγ : ℕ) (β γ : Fin k → K),
    Function.Injective β → (∀ j, β j ≠ 0) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) →
    (∀ j, formHeightInProof (β j) ≤ hβ) → (∀ j, formHeightInProof (γ j) ≤ hγ) → ∀ r : ℕ, r < L →
    ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ ArithmeticRothCondition α ∧ (∀ s, e s ≠ 0) ∧
      (∀ s, formHeightInProof (α s) ≤ L * hβ) ∧ (∀ s, formHeightInProof (e s) ≤ k * (hγ + L * hβ + 1)) ∧
      ∀ m : ℕ, ∑ j, γ j * β j ^ (L * m + r) = ∑ s, e s * α s ^ m

def NumberFieldFormHeightCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K),
    formHeight x ≤ ∑ j, formHeightInProof (x j) ∧ affineHeight x ≤ formHeight x

def UnivFilterCondition_8 : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ) (R : ℝ), 0 < R → (∀ m, (univFilter_7 e z R m).im = 0) →
    ∀ m₁, (univFilter_7 e z R m₁).re < 0 → ∀ M : ℕ, ∃ m, M ≤ m ∧ (univFilter_7 e z R m).re < 0

def ArithmeticRothCondition_40 : Prop := ArithmeticRothCondition_20 → UnivFilterCondition_8

def NumberFieldStarRingEndCondition_5 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h D : ℕ) (α e : Fin n → K),
    ArithmeticRothCondition α → (∀ s, e s ≠ 0) → (∀ s, formHeightInProof (α s) ≤ h) →
    (∀ s, formHeightInProof (e s) ≤ h) → Real.log |(discr K : ℝ)| ≤ D →
    (∀ m, (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0) →
    ∀ R : ℝ, (∃ s, ‖σ (α s)‖ = R) → (∀ s, ‖σ (α s)‖ ≤ R) →
    ∀ m, rangeSup_2 A n (Module.finrank ℚ K) h D ≤ m →
      (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 ∧
      ((0 < (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m).re ∧
          0 < (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).re) ∨
        ((arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m).re < 0 ∧
          (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0))

def ComputableConditionCondition_9 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ, NumberFieldStarRingEndCondition_2 → InjectiveUnivFilterCondition → NumberFieldCardCondition_7 → NumberFieldFormHeightCondition_2 →
    ComputableCondition_9 A → NumberFieldStarRingEndCondition_5 A

def NumberFieldFinrankCondition_173 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Fin n → K) (h : ℕ), (∀ j, μ j ≠ 0) →
    (∀ j, formHeightInProof (μ j) ≤ h) →
    ∃ (r : ℕ) (b : Fin r → Fin n → ℤ),
      (∀ i j, |b i j| ≤ arithmeticRoth_19 n (Module.finrank ℚ K) h) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b i j) ^ m = 1) ∧
      ∀ c : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) →
        ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)

def ArithmeticRothCondition_41 : Prop := NumberFieldFinrankCondition_86 → NumberFieldFinrankCondition_102 → NumberFieldCardCondition_7 → NumberFieldFinrankCondition_173

def NumberFieldMatrixCondition_35 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, formHeightInProof (c i) ≤ h) →
    ∃ A : Matrix (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (Polynomial K),
      (∀ a b, (A a b).natDegree ≤ arithmeticRoth_14 s D₀) ∧
      (∀ a b l, formHeightInProof ((A a b).coeff l) ≤ arithmeticRoth_17 s m D₀ h) ∧
      ∀ (u : ℂ) (x : Fin s → ℂ), (∀ j, x j ≠ 0) →
        (∀ j, x j ^ (arithmeticRoth_8 s D₀ : ℤ) - x j ^ (-(arithmeticRoth_8 s D₀ : ℤ)) =
          -u * ∑ i, (e i j : ℂ) * σ (c i) * arithmeticRoth_11 x (e i)) →
        ∀ a, ∑ b, ((A a b).map σ).eval u * arithmeticRoth_11 x (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) b) =
          arithmeticRoth_16 (fun i => σ (c i)) e x * arithmeticRoth_11 x (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a)

def MatrixPolynomialCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ)) (y₀ : ℂ),
    (∀ ε : ℝ, 0 < ε → ∀ U : ℝ, ∃ u y : ℂ, U ≤ ‖u‖ ∧ ‖y - y₀‖ < ε ∧
      ((polynomialInProof_14 A).map (Polynomial.evalRingHom y)).eval u = 0) →
    (polynomialInProof_14 A).leadingCoeff.eval y₀ = 0

def NumberFieldMatrixCondition_30 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] (T hA : ℕ)
    (A : Matrix ι ι (Polynomial K)), (∀ a b, (A a b).natDegree ≤ T) →
    (∀ a b l, formHeightInProof ((A a b).coeff l) ≤ hA) →
    (∀ i l, formHeightInProof (((polynomialInProof_14 A).coeff i).coeff l) ≤ factorialInProof_32 (Fintype.card ι) T hA) ∧
      ∀ i, ((polynomialInProof_14 A).coeff i).natDegree ≤ Fintype.card ι

def NumberFieldCondition_39 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, formHeightInProof (c i) ≤ h) →
    (∀ x, ArithmeticRothCondition_2 x → (arithmeticRoth_16 (fun i => σ (c i)) e x).im = 0) →
    (∀ x, ArithmeticRothCondition_2 x → 0 ≤ (arithmeticRoth_16 (fun i => σ (c i)) e x).re) ∨
      ∃ x, ArithmeticRothCondition_2 x ∧ (arithmeticRoth_16 (fun i => σ (c i)) e x).re ≤
        -1 / (factorialInProof_36 (Module.finrank ℚ K) s m D₀ h : ℝ)

def ArithmeticRothCondition_34 : Prop :=
  ArithmeticRothCondition_32 → NumberFieldMatrixCondition_35 → MatrixPolynomialCondition_2 → NumberFieldMatrixCondition_30 → NumberFieldPolynomialCondition_7 →
    NumberFieldCardCondition_7 → NumberFieldCondition_39

def NumberFieldStarRingEndCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h : ℕ) (α e : Fin n → K) (R : ℝ),
    (∀ s, α s ≠ 0) → (∀ s, formHeightInProof (α s) ≤ h) → (∀ s, formHeightInProof (e s) ≤ h) →
    (∀ m, (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0) →
    (∃ m₁, (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) →
    ∀ N₀ : ℕ, ∃ m, N₀ ≤ m ∧ m < N₀ + torsionBoundFactorial n (Module.finrank ℚ K) h ∧
      (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0

def ArithmeticRothCondition_33 : Prop :=
  NumberFieldTorsionBoundCondition → NumberFieldFinrankCondition_173 → SubmoduleSpanCondition_17 → ArithmeticRothCondition_12 → NumberFieldCondition_39 →
    NumberFieldCardCondition_7 → NumberFieldStarRingEndCondition_4

def ComputableCondition_47 : Prop :=
  ∀ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (C : ℕ × ℕ → ℕ), Computable A → Computable C →
    Computable₂ (rangeFactorial_5 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))) ∧
      Computable₂ (rangeFactorial_3 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d)))

end Arithmetic.Roth.Subspace
