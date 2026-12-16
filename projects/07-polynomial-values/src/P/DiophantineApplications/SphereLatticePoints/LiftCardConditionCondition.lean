module
public import P.DiophantineApplications.SphereLatticePoints.EtaleCoordinates
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
open MeasureTheory Arithmetic.V.EffectiveForm

def CardCondition_52 (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ (a b : ℤ) (T : Finset (Fin 4 → ℤ)),
  (∀ x ∈ T, (∀ i, (N : ℤ) ≤ x i ∧ x i ≤ 2 * N) ∧ ∑ i, x i = a ∧ ∑ i, x i ^ 3 = b) →
    (T.card : ℝ) ≤ K n * (N : ℝ) ^ (1 / (n + 1) : ℝ)

def IccExpCondition_2 (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ a : ℤ → ℂ,
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 ≤
      K n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k‖ ^ 2) ^ 4

def CardConditionIccConditionCondition : Prop := ∀ K : ℕ → ℕ, CardCondition_52 K → IccCondition fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def IccExpCondition : Prop := ∀ (N : ℕ) (a : ℤ → ℂ),
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 =
      ∫ t, ‖mFourierInProof (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8

def LogCondition_10 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ,
  (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) ≤ G' n

def LiftCardConditionCondition_4 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → CardCondition_52 G → IccExpCondition_2 G'

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
