import P.MilnorWoodMethod.NormalCrossingCharts.System
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

structure SubmoduleMatrixCondition_3 {n : ℕ} (X : submoduleInProof_4 n) : Type 1 where
  Ω : Type
  [field : Field Ω]
  [charZero : CharZero Ω]
  [algebra : Algebra X.K Ω]
  u : Ω
  D : Fin (n + 1) → Derivation ℚ Ω Ω
  free : Transcendental X.K u
  top : IntermediateField.adjoin X.K {u} = ⊤
  euler : D 0 u = u ∧ ∀ a, D 0 (algebraMap X.K Ω a) = 0
  extend : ∀ j : Fin n, D j.succ u = 0 ∧ ∀ a, D j.succ (algebraMap X.K Ω a) = algebraMap X.K Ω (X.D j a)

attribute [instance] SubmoduleMatrixCondition_3.field SubmoduleMatrixCondition_3.charZero SubmoduleMatrixCondition_3.algebra

def ContinuousOnPtsCondition (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω) (w : Ω) : Prop :=
  O.valuation w = 1 ∧ ∀ (P : Polynomial K) (i : ℕ),
    O.valuation (algebraMap K Ω (P.coeff i)) ≤ O.valuation (Polynomial.aeval w P)

def System.CoeffAlgebraMapCondition (Q : System) {n : ℕ} (X : submoduleInProof_4 n) (c : ℕ) (x : Fin Q.N → X.K) : Prop := Q.IsPointInProof x ∧ Q.LowOrbitRangeActionData x ∧
  (Q.formsImpl x).encard ≤ c ∧ (∃ p₀, 0 < Q.wt p₀ ∧ x p₀ = 1) ∧ ∀ l, ∃ p, Q.pow x p = X.τ l

def System.coneImpl (Q : System) {n : ℕ} {X : submoduleInProof_4 n} (R : SubmoduleMatrixCondition_3 X) (x : Fin Q.N → X.K) : Fin Q.N → R.Ω :=
  Q.evalIff R.u (algebraMap X.K R.Ω ∘ x)

def SubmoduleCondition_86 : Prop := ∀ (n : ℕ) (X : submoduleInProof_4 n), Nonempty (SubmoduleMatrixCondition_3 X)

def ConeCondition_2 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (w : Ω) (O : ValuationSubring K),
  Transcendental K w → ∃ O' : ValuationSubring Ω, O'.comap (algebraMap K Ω) = O ∧ ContinuousOnPtsCondition K O' w

def NumberFieldFinitePlaceCondition_2 : Prop := ∀ (n : ℕ) (X : submoduleInProof_4 n) (O : ValuationSubring X.K), IsDivisorialImpl n O →
  ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ ∀ x, O.valuation x < 1 → x / π ∈ O

def SubmoduleValuationSubringCondition_7 : Prop := ∀ (n : ℕ) (X : submoduleInProof_4 n) (O : ValuationSubring X.K), IsDivisorialImpl n O →
  (∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), eNNReal_2 E u = 1 ∧ ∀ j x, E j x / x ∈ O) ∧
  ∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), eNNReal_2 E u = 1 ∧ (∀ i, O.valuation (u i) = 1) ∧
    ∀ j, ∀ x ∈ O, E j x ∈ O

def InfinitePlaceFinitePlaceCondition_2 : Prop := ∀ (n : ℕ) (X Y : submoduleInProof_4 n) (ι : Y.K →+* X.K) (R : SubmoduleMatrixCondition_3 X) (a : X.K) (O : ValuationSubring R.Ω),
  ι ∘ Y.τ = X.τ → a ≠ 0 → ContinuousOnPtsCondition X.K O (R.u * algebraMap X.K R.Ω a) →
  IsDivisorialImpl n (O.comap ((algebraMap X.K R.Ω).comp ι)) → ∃ u u' : Fin n → Y.K,
    (∀ i, O.valuation (algebraMap X.K R.Ω (ι (u' i))) = 1) ∧ ∀ ξ : Fin (n + 1) → R.Ω,
      (∀ i, ξ i ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (Set.range (algebraMap X.K R.Ω ∘ ι)))) →
      O.valuation (eNNReal_2 R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (eNNReal_2 Y.D u))) ∧
        ((∀ i, O.valuation (ξ i) = 1) →
          O.valuation (eNNReal_2 R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (eNNReal_2 Y.D u'))))

def SubmoduleValuationSubringCondition_2 : Prop := ∀ (n : ℕ) (X : submoduleInProof_4 n) (R : SubmoduleMatrixCondition_3 X) (O : ValuationSubring R.Ω) (ξ : Fin (n + 1) → R.Ω),
  (∀ a, algebraMap X.K R.Ω a ∈ O) → (O.valuation R.u = 1 → ∀ i, O.valuation (ξ i) = 1) → eNNReal_2 R.D ξ ∈ O

def TranscendentalSubfieldCondition : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (u : Ω), Transcendental K u →
  (∀ (K₀ : Subfield K) (P : Polynomial K), Polynomial.aeval u P ∈ Subfield.closure (insert u (algebraMap K Ω '' K₀)) →
    ∀ i, P.coeff i ∈ K₀) ∧
  (IntermediateField.adjoin K {u} = ⊤ → ∀ (f : Ω) (e : ℕ), (∀ O : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ O) →
    (u ∈ O → f ∈ O) ∧ (u ∉ O → f / u ^ e ∈ O)) → ∃ P : Polynomial K, P.natDegree ≤ e ∧ Polynomial.aeval u P = f)

def ScaleAlgebraMapCondition : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
  (μ : L), Q.ModelCondition → Q.IsPointInProof x → μ ≠ 0 → Q.IsPointInProof (Q.evalIff μ (ρ ∘ x)) ∧
    (∀ p, Q.pow (Q.evalIff μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p)) ∧ (Q.LowOrbitRangeActionData x → Q.LowOrbitRangeActionData (Q.evalIff μ (ρ ∘ x)) ∧
      Q.formsImpl (Q.evalIff μ (ρ ∘ x)) = (fun z => (z.1, Q.evalIff μ (ρ ∘ z.2))) '' Q.formsImpl x ∧
      ∀ (O : ValuationSubring L) (a : K), Q.BelowInProof x (O.comap ρ) a → Q.BelowInProof (Q.evalIff μ (ρ ∘ x)) O (μ * ρ a))

def SystemSubmoduleCondition_7 : Prop := ∀ (Q : System) (n c j k : ℕ) (X : submoduleInProof_4 n) (R : SubmoduleMatrixCondition_3 X) (x : Fin Q.N → X.K), Q.ModelCondition → Q.SubgroupCoreConditionCondition →
  Q.CoeffAlgebraMapCondition X c x → ∃ f ∈ gen (Q.coneImpl R x), f ≠ 0 ∧ ∀ O : ValuationSubring R.Ω, (∀ a : ℚ, (a : R.Ω) ∈ O) →
    ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.coneImpl R x)) ∧ (Q.ValuationCondition (Q.coneImpl R x) O → ∀ i, O.valuation (ξ i) = 1) ∧
      ∀ a, Q.BelowInProof (Q.coneImpl R x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (Q.pow (Q.coneImpl R x) p) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.existsLogCard c) * (Q.pow (Q.coneImpl R x) p ^ k * f)) ≤
          B ^ (n + 3) * O.valuation (eNNReal_2 R.D ξ) ^ (j * Q.existsLogCard c + k * Q.E + 1)

def System.FormsEvalIffCondition (Q : System) {n : ℕ} {X Y : submoduleInProof_4 n} (ι : Y.K →+* X.K) (x : Fin Q.N → X.K) (a : X.K)
    (z : Fin Q.r × (Fin Q.N → X.K)) (l : Fin Q.q) (x' z' : Fin Q.N → Y.K) : Prop := ι ∘ Y.τ = X.τ ∧ a ≠ 0 ∧
  z ∈ Q.formsImpl x ∧ ι ∘ x' = Q.evalIff a⁻¹ x ∧ ι ∘ z' = Q.evalIff a⁻¹ z.2 ∧ aeval z' (Q.δ z.1 l) ≠ 0

def SystemSubmoduleCondition : Prop := ∀ (Q : System) (n c j : ℕ) (X : submoduleInProof_4 n) (x : Fin Q.N → X.K), Q.ModelCondition → Q.SubgroupCoreConditionCondition → Q.CoeffAlgebraMapCondition X c x →
  ∃ (i : ℕ) (F : X.K), i ≤ (n + 3) * Q.W ∧ F ≠ 0 ∧ (∀ a ≠ (0 : X.K), F ∈ gen (Q.evalIff a⁻¹ x)) ∧ ∀ p p',
    (∀ O, ∀ a ≠ (0 : X.K), IsDivisorialImpl n O → Q.BelowInProof x O a → ∃ u, X.Le O ((j * Q.existsLogCard c + (n + 5) * Q.E + 1) * Q.W)
      (Q.pow x p * Q.pow x p' * a ^ ((j * Q.existsLogCard c + i) * Q.W) * F) u) ∧
    ∀ (Y : submoduleInProof_4 n) (ι : Y.K →+* X.K) a z l x' z' b, Q.FormsEvalIffCondition ι x a z l x' z' →
      ι b = Q.pow x p * Q.pow x p' * a ^ ((j * Q.existsLogCard c + i) * Q.W) * F →
        Y.IsDivisorialValuationCondition (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') ((j * Q.existsLogCard c + (n + 5) * Q.E + 1) * Q.W) b

def SubmoduleConditionConeCondition_4 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → SubmoduleCondition_86
def SubmoduleConditionConeCondition_3 : Prop := CharZeroValuationSubringCondition_10 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → NumberFieldFinitePlaceCondition_2 → SubmoduleValuationSubringCondition_7
def SubmoduleConditionConeCondition : Prop := SubmoduleENNRealCondition → SubmoduleValuationSubringCondition_7 → InfinitePlaceFinitePlaceCondition_2
def SubmoduleConditionConeCondition_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ScaleAlgebraMapCondition → SystemSubmoduleCondition_7
def SubmoduleConditionConeCondition_5 : Prop := SubmoduleENNRealCondition → SubmoduleCondition_86 → ConeCondition_2 → InfinitePlaceFinitePlaceCondition_2 → SubmoduleValuationSubringCondition_2 → TranscendentalSubfieldCondition → ScaleAlgebraMapCondition → SystemSubmoduleCondition_7 →
  SystemSubmoduleCondition

end Arithmetic.MilnorWood.Cone
