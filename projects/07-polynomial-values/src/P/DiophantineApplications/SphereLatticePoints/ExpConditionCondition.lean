module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
open UnitAddTorus MeasureTheory Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

def expInProof_30 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) : ℂ :=
  ∑ x ∈ piFinsetIcc_2 d n, a x * mFourier x t

def ExpCondition_26 (K : ℝ → ℝ) : Prop := ∀ p : ℝ, 4 ≤ p → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  ∫ t, ‖expInProof_30 4 n a t‖ ^ p ≤
    (625 * K ε) ^ ((p - 4) / 4) * K ε * (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) * arithmeticInProof_42 4 n a ^ (p / 2)

def ExpCondition_22 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ), ∫ t, ‖expInProof_30 d n a t‖ ^ 4 ≤ ballDetIdentity d n a

def SubringGenCondition_4 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)),
  ‖expInProof_30 d n a t‖ ^ 2 ≤ (piFinsetIcc_2 d n).card * arithmeticInProof_42 d n a

def CardCondition_45 : Prop := ∀ n : ℕ, 1 ≤ n →
  ((piFinsetIcc_2 4 n).card : ℝ) ^ 4 ≤ 625 * (n : ℝ) ^ 2 * ballDetIdentity 4 n (fun _ => 1)

def ExpCardCondition_2 : Prop := ∀ (p : ℝ), 4 ≤ p → ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  ∫ t, ‖expInProof_30 d n a t‖ ^ p ≤
    ((piFinsetIcc_2 d n).card * arithmeticInProof_42 d n a) ^ ((p - 4) / 2) * ∫ t, ‖expInProof_30 d n a t‖ ^ (4 : ℝ)

def ArithmeticConditionCondition_56 : Prop := ∀ K : ℝ → ℝ, ArithmeticCondition_107 K → ∀ ε > (0 : ℝ), 0 ≤ K ε

def ExpConditionCondition_9 : Prop := ∀ K : ℝ → ℝ, (∀ ε > (0 : ℝ), 0 ≤ K ε) → ArithmeticCondition_107 K → ExpCondition_26 K

end Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
