module
public import P.EffectiveHeightBounds.FormHeights.NumberFieldLinearIndependent
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def consInProof_6 (a x : Fin n → K) : Fin (n + 1) → K := Fin.cons (-1) fun i => a i * x i

def NumberFieldFinitePlaceCondition_21 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (T : Finset (FinitePlace K)) (a x : Fin n → K),
    (∀ i, FinitePlaceCondition T (x i)) → ∑ i, a i * x i = 1 →
    (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      NoVanishingSubsum (consInProof_6 a x) ∧
      logRadical (consInProof_6 a x) ≤ Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight a ∧
      formHeight x ≤ affineHeight (consInProof_6 a x) + n * formHeight a

def NumberFieldFormHeightCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a x : Fin 1 → K), a 0 * x 0 = 1 → formHeight x ≤ formHeight a

def UnivGcdCondition_7 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) →
    affineHeight (fun i => (a i : ℚ)) = Real.log (arithmeticRoth_4 a) ∧
    logRadical (fun i => (a i : ℚ)) ≤ Real.log (primeFactorsInProof (∏ j, (a j).natAbs)) ∧
    (1 : ℝ) ≤ primeFactorsInProof (∏ j, (a j).natAbs) ∧ ∀ i, |(a i : ℝ)| ≤ arithmeticRoth_4 a

def UnivGcdCondition_6 : Prop :=
  (∀ a : Fin 2 → ℤ, a 0 + a 1 = 0 → Finset.univ.gcd a = 1 → ∀ i, |a i| = 1) ∧
    Real.log |(discr ℚ : ℝ)| = 0

def arithmeticRoth_46 (A : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  A n d 0 + (n.choose 2 + 1) * (2 * n + 1) + n + 1

def arithmeticRoth_49 (A : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * A n 1 0 + n.choose 2 + 1

end Arithmetic.Roth.Subspace
