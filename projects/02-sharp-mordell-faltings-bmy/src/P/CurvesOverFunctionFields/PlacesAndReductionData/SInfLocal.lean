import Mathlib

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module
open scoped NNReal

def logLeNatAbs (x : ℝ≥0) : ℝ := -Real.log x

section Local
variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def UnivSupCondition (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ a : Fin r → Ω, ν (∑ i, a i • e i) = Finset.univ.sup fun i => b (a i)

def PeriodPairMatrixPrimData (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) : Prop :=
  ∃ (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ UnivSupCondition b ν e

variable (Ω) in
def integralIdentity (ν : V → ℝ≥0) (e : Fin r → V) : ℝ≥0 := ⨅ g : Matrix.SpecialLinearGroup (Fin r) Ω, ∏ i, ν (∑ j, g.1 i j • e j)

open Classical in
def algebraMapIdentity (W : Submodule Ω V) : Fin (finrank Ω W) → V :=
  if _h : Module.Finite Ω W then fun i => (finBasis Ω W i).1 else 0

def drop (ν ν' : V → ℝ≥0) (W : Submodule Ω V) : ℝ := logLeNatAbs (integralIdentity Ω ν (algebraMapIdentity W)) - logLeNatAbs (integralIdentity Ω ν' (algebraMapIdentity W))

def adjoinRootMaximalIdeal (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) (y : V') : ℝ≥0 := sInf {s | ∃ v ∈ W, f v = y ∧ ν v = s}

def expLen (b : Valuation Ω ℝ≥0) (A : Set V) (v : V) : ℝ≥0 :=
  sInf {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}

end Local

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure ElimInrCondition : Prop where
  char : CharZero L
  isAlgClosedInProof_2 : IsAlgClosed L
  closed : IsAlgClosed Ω
  trans : Transcendental L t
  alg : Algebra.IsAlgebraic L⟮t⟯ Ω

def FieldPointAbsoluteValueStrictData : Type := {b : Valuation Ω ℝ≥0 // (∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1) ∧
  (logLeNatAbs (b t) = -1 ∨ ∃ c : L, logLeNatAbs (b (t - algebraMap L Ω c)) = 1)}

def GenElimCondition : Type := {N : IntermediateField L⟮t⟯ Ω // FiniteDimensional L⟮t⟯ N}

variable {L t}

def FieldPointAbsoluteValueStrictData.MatrixAlgCondition (b : FieldPointAbsoluteValueStrictData L t) (γ : Ω → Ω) (b' : FieldPointAbsoluteValueStrictData L t) : Prop := ∀ a, b'.1 a = b.1 (γ a)

def FieldPointAbsoluteValueStrictData.ReadCondition (N : GenElimCondition L t) (b b' : FieldPointAbsoluteValueStrictData L t) : Prop := ∀ a ∈ N.1, b.1 a = b'.1 a

def FieldPointAbsoluteValueStrictData.mvPolynomialIdentity (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) : ℝ := sInf {s | 0 < s ∧ ∃ w ∈ N.1, logLeNatAbs (b.1 w) = s}

def CharZeroIsHomogeneousCondition (p : FieldPointAbsoluteValueStrictData L t → Prop) : Prop := ∃ a : Ω, a ≠ 0 ∧ ∀ b : FieldPointAbsoluteValueStrictData L t, b.1 a = 1 → p b

def SubmoduleColIdentityCondition (φ : FieldPointAbsoluteValueStrictData L t → ℝ) : Prop := (∃ N, ∀ b b', FieldPointAbsoluteValueStrictData.ReadCondition N b b' → φ b = φ b') ∧ CharZeroIsHomogeneousCondition fun b => φ b = 0

open Classical in
structure SmulPlaceReadConditionSInfData (I : (FieldPointAbsoluteValueStrictData L t → ℝ) → ℝ) : Prop where
  add : ∀ φ ψ, SubmoduleColIdentityCondition φ → SubmoduleColIdentityCondition ψ → I (φ + ψ) = I φ + I ψ
  smul : ∀ (c : ℝ) φ, SubmoduleColIdentityCondition φ → I (c • φ) = c * I φ
  nonneg : ∀ φ, SubmoduleColIdentityCondition φ → 0 ≤ φ → 0 ≤ I φ
  place : ∀ (N : GenElimCondition L t) b, I (fun b' => if FieldPointAbsoluteValueStrictData.ReadCondition N b b' then b.mvPolynomialIdentity N else 0) = 1 / finrank L⟮t⟯ N.1

def eNNRealLeBall : (FieldPointAbsoluteValueStrictData L t → ℝ) → ℝ := Classical.epsilon SmulPlaceReadConditionSInfData

variable {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

def AlgOfSizeQuotOfSizeCondition (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ (γ : Ω ≃ₐ[N.1] Ω) b b', b.MatrixAlgCondition γ b' → ∀ a : Fin r → Ω, ν b' (∑ i, a i • e i) = ν b (∑ i, γ (a i) • e i)

def SubmoduleSpanCondition_2 (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) : Prop := (∀ b, PeriodPairMatrixPrimData b.1 (ν b) W) ∧
  ∃ (N : GenElimCondition L t) (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ AlgOfSizeQuotOfSizeCondition N ν e ∧
    CharZeroIsHomogeneousCondition fun b => UnivSupCondition b.1 (ν b) e

def integralIdentity_2 (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) : ℝ := eNNRealLeBall fun b => logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity W))

def arithmeticInProof_9 (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (v : V) : ℝ := eNNRealLeBall fun b => logLeNatAbs (ν b v)

def FinrankIntegralIdentityCondition (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ) : Prop :=
  ∀ W' ≤ W, -(a * (finrank Ω W - finrank Ω W' : ℝ)) ≤ integralIdentity_2 ν W - integralIdentity_2 ν W'

end Arithmetic.FunctionFieldCurves
