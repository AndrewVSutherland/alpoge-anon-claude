import P.CurvesOverFunctionFields.PlacesAndReductionData.NormValuationMeanVData
import P.CurvesOverFunctionFields.PlacesAndReductionData.CardInjectiveSupportMonomialPrimes

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module
open scoped NNReal

def ValuationSubmoduleCondition_5 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W W' : Submodule Ω V), PeriodPairMatrixPrimData b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      UnivSupCondition b ν (Fin.append e e')

def ValuationMatrixCondition_3 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), UnivSupCondition b ν e →
    integralIdentity Ω ν (fun i => ∑ j, g i j • e j) = b g.det

def ValuationSubmoduleCondition_9 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ UnivSupCondition b ν e ∧ UnivSupCondition b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, logLeNatAbs (b (c i))

def ValuationSubmoduleCondition_8 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W → PeriodPairMatrixPrimData b (ν ⊔ ν') W

def ValuationSubmoduleCondition_6 : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
  [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V),
    PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b (adjoinRootMaximalIdeal ν f W) (W.map f) ∧ ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = adjoinRootMaximalIdeal ν f W y

def ValuationSubmoduleCondition_7 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W W' : Submodule Ω V) (c : ℝ≥0), PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * logLeNatAbs c ≤ drop ν ν' W'

def ValuationSubmoduleCondition_4 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V) (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    PeriodPairMatrixPrimData b ν W → PeriodPairMatrixPrimData b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, logLeNatAbs (c j) - logLeNatAbs (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

def PlaceCondition_9 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (P : PlaceImpl L N.1), ∃ b : FieldPointAbsoluteValueStrictData L t, ∀ a : N.1, b.1 a ≤ 1 ↔ a ∈ P.R

def SurjectiveReadConditionCondition {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : GenElimCondition L t)
    (π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1) : Prop :=
  Function.Surjective π ∧ (∀ b b', π b = π b' ↔ FieldPointAbsoluteValueStrictData.ReadCondition N b b') ∧
    ∀ b (a : N.1), logLeNatAbs (b.1 a) = (π b).valuationIdentity a * b.mvPolynomialIdentity N

def PlaceCondition_8 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ N : GenElimCondition L t, IrreducibleSubmoduleCondition L N.1 ∧ ∃ π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1, SurjectiveReadConditionCondition N π

def PlaceSumCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1), SurjectiveReadConditionCondition N π → ∀ ψ : PlaceImpl L N.1 →₀ ℝ,
    SubmoduleColIdentityCondition (fun b => ψ (π b) * b.mvPolynomialIdentity N) ∧
      eNNRealLeBall (fun b => ψ (π b) * b.mvPolynomialIdentity N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1

def PlaceFrameCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1), SurjectiveReadConditionCondition N π → ∀ X : Frame L N.1, (X.x : Ω) = t →
    ∀ b, X.K (π b) * b.mvPolynomialIdentity N = 1 - b.mvPolynomialIdentity N + 2 * min 0 (logLeNatAbs (b.1 t))

def ArithmeticCondition_579 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  SmulPlaceReadConditionSInfData (eNNRealLeBall (L := L) (t := t))

def ArithmeticCondition_497 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (f : ℝ → ℝ → ℝ) (φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ), f 0 0 = 0 → SubmoduleColIdentityCondition φ → SubmoduleColIdentityCondition ψ → SubmoduleColIdentityCondition fun b => f (φ b) (ψ b)

def ArithmeticCondition_355 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b

def ReadConditionCondition_7 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), CharZeroIsHomogeneousCondition fun b' => ¬FieldPointAbsoluteValueStrictData.ReadCondition N b b'

def ReadConditionCondition_8 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (p : FieldPointAbsoluteValueStrictData L t → Prop), CharZeroIsHomogeneousCondition p →
    ∃ s : Finset (FieldPointAbsoluteValueStrictData L t), ∀ b, p b ∨ ∃ b' ∈ s, FieldPointAbsoluteValueStrictData.ReadCondition N b b'

def ArithmeticCondition_550 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ a : Ω, a ≠ 0 → SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 a)) ∧ eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 a)) = 0

def ArithmeticCondition_520 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : FieldPointAbsoluteValueStrictData L t), ∃ b', b.MatrixAlgCondition γ b'

def ReadConditionCondition_6 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (b b' : FieldPointAbsoluteValueStrictData L t), FieldPointAbsoluteValueStrictData.ReadCondition N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition γ b'

def ArithmeticCondition_369 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ), SubmoduleColIdentityCondition φ → (∀ b b', b.MatrixAlgCondition γ b' → ψ b = φ b') →
    SubmoduleColIdentityCondition ψ ∧ eNNRealLeBall ψ = eNNRealLeBall φ

def AlgebraMapCondition_25 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (b : FieldPointAbsoluteValueStrictData L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1

def ArithmeticCondition_332 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), 0 < b.mvPolynomialIdentity N ∧ (∃ w ∈ N.1, logLeNatAbs (b.1 w) = b.mvPolynomialIdentity N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, logLeNatAbs (b.1 a) = n * b.mvPolynomialIdentity N

def IsGaloisCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N : GenElimCondition L t) (s : Finset Ω), ∃ N' : GenElimCondition L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧
    IsGalois L⟮t⟯ N'.1

def IsPrimitiveRootAlgebraMapCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (N N' : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) (w : Ω), w ∈ N.1 → logLeNatAbs (b.1 w) = b.mvPolynomialIdentity N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.MatrixAlgCondition γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧
      (∀ a ∈ N'.1, ∃ n : ℤ, logLeNatAbs (b.1 a) = n * logLeNatAbs (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

def VSubmoduleCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W W' : Submodule Ω V), SubmoduleSpanCondition_2 ν W → W' ≤ W → SubmoduleSpanCondition_2 ν W'

def VSpanCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → SubmoduleColIdentityCondition (fun b => logLeNatAbs (integralIdentity Ω (ν b) e)) ∧
      integralIdentity_2 ν (.span Ω (Set.range e)) = eNNRealLeBall (fun b => logLeNatAbs (integralIdentity Ω (ν b) e)) ∧ (∃ N, AlgOfSizeQuotOfSizeCondition N ν e) ∧
        CharZeroIsHomogeneousCondition fun b => UnivSupCondition b.1 (ν b) e

def VSubmoduleCondition_2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) (v : V), SubmoduleSpanCondition_2 ν W → v ∈ W → v ≠ 0 →
    SubmoduleColIdentityCondition (fun b => logLeNatAbs (ν b v)) ∧ integralIdentity_2 ν (Ω ∙ v) = arithmeticInProof_9 ν v

def VSubmoduleCondition_10 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν ν' : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V), SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' W →
    SubmoduleColIdentityCondition (fun b => drop (ν b) (ν' b) W) ∧ integralIdentity_2 ν W - integralIdentity_2 ν' W = eNNRealLeBall fun b => drop (ν b) (ν' b) W

def VSubmoduleCondition_3 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V), SubmoduleSpanCondition_2 ν W →
    SubmoduleSpanCondition_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (W.map f) ∧
      integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (W.map f) = integralIdentity_2 ν W - integralIdentity_2 ν (W ⊓ LinearMap.ker f)

def VSubmoduleCondition_7 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V)
    (φ : FieldPointAbsoluteValueStrictData L t → ℝ≥0), SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' (W.map f) → (∀ b, 0 < φ b) → SubmoduleColIdentityCondition (fun b => logLeNatAbs (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      integralIdentity_2 ν W - integralIdentity_2 ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * eNNRealLeBall (fun b => logLeNatAbs (φ b)) ≤
        integralIdentity_2 ν' (W.map f)

def VSubmoduleCondition_9 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (A B : Submodule Ω V), SubmoduleSpanCondition_2 ν (A ⊔ B) →
    integralIdentity_2 ν A + integralIdentity_2 ν B ≤ integralIdentity_2 ν (A ⊔ B) + integralIdentity_2 ν (A ⊓ B)

def VSubmoduleCondition_8 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' W' →
    SubmoduleSpanCondition_2 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      integralIdentity_2 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = integralIdentity_2 ν W + integralIdentity_2 ν' W'

def VSubmoduleCondition_5 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), SubmoduleSpanCondition_2 ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ integralIdentity_2 ν W / finrank Ω W - ε ≤ arithmeticInProof_9 ν v

def VSubmoduleCondition_4 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V), SubmoduleSpanCondition_2 ν W → ∃ a, FinrankIntegralIdentityCondition ν W a

def VCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (hZeroGe_7 : FieldPointAbsoluteValueStrictData L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') (W : Submodule Ω V) (W' : Submodule Ω V') (a a' : ℝ), SubmoduleSpanCondition_2 ν W → SubmoduleSpanCondition_2 ν' W' →
    SubmoduleSpanCondition_2 hZeroGe_7 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', hZeroGe_7 b (f v v') ≤ ν b v * ν' b v') → FinrankIntegralIdentityCondition ν W a → FinrankIntegralIdentityCondition ν' W' a' →
      FinrankIntegralIdentityCondition hZeroGe_7 (Submodule.map₂ f W W') (a + a')

def VLinearIndependentCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : FieldPointAbsoluteValueStrictData L t),
    LinearIndependent Ω e → AlgOfSizeQuotOfSizeCondition N ν e → PeriodPairMatrixPrimData b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        UnivSupCondition b.1 (ν b) fun i => c i • ∑ j, g i j • e j

def VLinearIndependentCondition_3 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → AlgOfSizeQuotOfSizeCondition N ν e → SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * integralIdentity_2 ν (.span Ω (Set.range e))

def MatrixCondition_61 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}
    (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  AlgOfSizeQuotOfSizeCondition N ν e ∧ ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ g : Matrix (Fin r) (Fin r) Ω, (∀ i j, g i j ∈ N.1) ∧
    UnivSupCondition b.1 (ν b) fun i => ∑ j, g i j • e j

def VLinearIndependentCondition_2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), LinearIndependent Ω e →
    AlgOfSizeQuotOfSizeCondition N ν e → SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)) → ∃ N' : GenElimCondition L t, N.1 ≤ N'.1 ∧ MatrixCondition_61 N' ν e

def LinearIndependentMatrixCondition_3 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ N : GenElimCondition L t, ∃ h : ℝ, ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (r : ℕ)
    (e : Fin r → V), 0 < r → LinearIndependent Ω e → MatrixCondition_61 N ν e → SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)) →
      ∃ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 ∧ integralIdentity_2 ν (.span Ω (Set.range e)) / r - h ≤ arithmeticInProof_9 ν v

def VSubmoduleCondition_6 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), SubmoduleSpanCondition_2 ν W → finrank Ω W = 2 → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ integralIdentity_2 ν W / 2 - ε ≤ arithmeticInProof_9 ν v


def ValuationCondition_14 : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  (b : Valuation Ω ℝ≥0), ContinuousEtaleCoordinatesCondition Ω V V' b

def ArithmeticCondition_247 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → BothOffVData L t

def ArithmeticAllDegreesFormCondition_2 : Prop := ValuationSubmoduleCondition_5

def ArithmeticCondition_578 : Prop := ValuationMatrixCondition_3

def ModelConditionCondition_20 : Prop := ValuationSubmoduleCondition_5 → ValuationMatrixCondition_3 → ValuationSubmoduleCondition_9

def ArithmeticCondition_118 : Prop := ValuationSubmoduleCondition_9 → ValuationSubmoduleCondition_8

def ArithmeticCondition_559 : Prop := ValuationSubmoduleCondition_5 → ValuationSubmoduleCondition_6

def ArithmeticCondition_349 : Prop := ValuationSubmoduleCondition_5 → ValuationMatrixCondition_3 → ValuationSubmoduleCondition_9 → ValuationSubmoduleCondition_6 → ValuationSubmoduleCondition_7

def ArithmeticCondition_405 : Prop := ValuationMatrixCondition_3 → ValuationSubmoduleCondition_9 → ValuationSubmoduleCondition_4

def AbcStatementRelativeInequalityAt_2 : Prop := IsGaloisCondition

def ArithmeticConditionCondition_74 : Prop := ArithmeticCondition_520

def FamIndepCondition : Prop := CardInjectiveSupportMonomialPrimes → IsGaloisCondition → PlaceCondition_9

def PlaceConditionCondition_7 : Prop := CardInjectiveSupportMonomialPrimes → PlaceCondition_9 → PlaceCondition_8

def PlaceConditionCondition_18 : Prop := CardInjectiveSupportMonomialPrimes → PlaceCondition_8 → ArithmeticCondition_332

def SchemeSettingIsCMConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceCondition_8 → AlgebraMapCondition_25

def FinrankConditionCutOutInWeight_4 : Prop := CardInjectiveSupportMonomialPrimes → IsGaloisCondition → PlaceCondition_8 → ReadConditionCondition_6

def PlaceConditionCondition_24 : Prop := CardInjectiveSupportMonomialPrimes → IsGaloisCondition → PlaceCondition_8 → ArithmeticCondition_332 → ArithmeticCondition_355

def ArithmeticConditionCondition_110 : Prop := IsGaloisCondition → ArithmeticCondition_355 → ArithmeticCondition_497

def PlaceConditionCondition_42 : Prop := CardInjectiveSupportMonomialPrimes → PlaceCondition_8 → ArithmeticCondition_332 → ReadConditionCondition_7

def PlaceConditionCondition_34 : Prop := CardInjectiveSupportMonomialPrimes → IsGaloisCondition → PlaceCondition_8 → ReadConditionCondition_8

def PlaceConditionCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → IsGaloisCondition → PlaceCondition_8 → ArithmeticCondition_332 → ReadConditionCondition_8 → ReadConditionCondition_7 → ArithmeticCondition_579

def AddCommMonoidCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceCondition_8 → ArithmeticCondition_332 → ReadConditionCondition_7 → ArithmeticCondition_579 → PlaceSumCondition

def PlaceConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → PlaceCondition_8 → ArithmeticCondition_332 → PlaceFrameCondition

def PlaceConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → IsGaloisCondition → PlaceCondition_8 → ArithmeticCondition_332 → ArithmeticCondition_579 → PlaceSumCondition → ArithmeticCondition_550

def PlaceConditionCondition_11 : Prop := CardInjectiveSupportMonomialPrimes → IsGaloisCondition → PlaceCondition_8 → ArithmeticCondition_332 → ArithmeticCondition_520 → ReadConditionCondition_6 → ReadConditionCondition_8 → ArithmeticCondition_579 → PlaceSumCondition → ArithmeticCondition_369

def NumberFieldMvPolynomialCondition_11 : Prop := CardInjectiveSupportMonomialPrimes → IsGaloisCondition → PlaceCondition_8 → ArithmeticCondition_332 → ReadConditionCondition_6 → IsPrimitiveRootAlgebraMapCondition

def ValuationConditionVSubmodule_4 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition

def ValuationConditionVSubmodule_6 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition

def ValuationConditionVSubmodule_10 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_2

def ValuationConditionVSpanCondition_2 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSpanCondition → VSubmoduleCondition_10

def ValuationConditionVSpanCondition : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSpanCondition → VSubmoduleCondition_8

def ValuationConditionVSubmodule_11 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_10 → VSubmoduleCondition_3

def ValuationConditionVSubmodule : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_3 → VSubmoduleCondition_7

def ValuationConditionVSubmodule_3 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_8 → VSubmoduleCondition_3 → VSubmoduleCondition_7 → VSubmoduleCondition_9

def ValuationConditionVSubmodule_12 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_2 → VSubmoduleCondition_4

def ValuationConditionCondition_48 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VLinearIndependentCondition

def ValuationConditionVSubmodule_8 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → CardInjectiveSupportMonomialPrimes → VSubmoduleCondition → VSpanCondition → VLinearIndependentCondition → VLinearIndependentCondition_3

def ValuationConditionVSubmodule_9 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition → VLinearIndependentCondition → VLinearIndependentCondition_2

def ValuationConditionVSubmodule_2 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → CardInjectiveSupportMonomialPrimes → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_2 → LinearIndependentMatrixCondition_3

def ValuationConditionVSubmodule_7 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → CardInjectiveSupportMonomialPrimes → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_2 → VLinearIndependentCondition_2 → LinearIndependentMatrixCondition_3 → VSubmoduleCondition_6

def ValuationConditionVSubmodule_13 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_2 → VSubmoduleCondition_3 → VSubmoduleCondition_4 → VSubmoduleCondition_9 → VSubmoduleCondition_6 → VSubmoduleCondition_5

def ValuationConditionVSubmodule_5 : Prop := ValuationCondition_14 → ArithmeticCondition_247 → VSubmoduleCondition → VSpanCondition → VSubmoduleCondition_2 → VSubmoduleCondition_3 → VSubmoduleCondition_7 → VSubmoduleCondition_4 → VSubmoduleCondition_5 → VCondition

structure CommonInterLevelVData : Prop where
  sub : ArithmeticAllDegreesFormCondition_2
  arithmeticCondition_102 : ArithmeticCondition_578
  common : ModelConditionCondition_20
  inter : ArithmeticCondition_118
  arithmeticCondition_112 : ArithmeticCondition_559
  arithmeticCondition_76 : ArithmeticCondition_349
  arithmeticCondition_95 : ArithmeticCondition_405
  level : AbcStatementRelativeInequalityAt_2
  move : ArithmeticConditionCondition_74
  extend : FamIndepCondition
  restr : PlaceConditionCondition_7
  valuationIdentity_2 : PlaceConditionCondition_18
  residue : SchemeSettingIsCMConditionCondition
  conj : FinrankConditionCutOutInWeight_4
  both : PlaceConditionCondition_24
  map₂ : ArithmeticConditionCondition_110
  off : PlaceConditionCondition_42
  finite : PlaceConditionCondition_34
  vInProof : PlaceConditionCondition_4
  sum : AddCommMonoidCondition
  frame : PlaceConditionCondition_2
  product : PlaceConditionCondition
  inv : PlaceConditionCondition_11
  powDvdIdeal : NumberFieldMvPolynomialCondition_11
  vInProof_3 : ValuationConditionVSubmodule_4
  vInProof_10 : ValuationConditionVSubmodule_6
  vInProof_4 : ValuationConditionVSubmodule_10
  vInProof_11 : ValuationConditionVSpanCondition_2
  dProd : ValuationConditionVSpanCondition
  vInProof_7 : ValuationConditionVSubmodule_11
  vInProof_15 : ValuationConditionVSubmodule
  vInProof_5 : ValuationConditionVSubmodule_3
  vInProof_12 : ValuationConditionVSubmodule_12
  vInProof_14 : ValuationConditionCondition_48
  vInProof_6 : ValuationConditionVSubmodule_8
  vInProof_2 : ValuationConditionVSubmodule_9
  vInProof_9 : ValuationConditionVSubmodule_2
  vInProof_13 : ValuationConditionVSubmodule_7
  vInProof_8 : ValuationConditionVSubmodule_13
  kerToTensorResidueField : ValuationConditionVSubmodule_5

end Arithmetic.FunctionFieldCurves
