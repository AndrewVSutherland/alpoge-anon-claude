module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting

variable {d : ℕ}

def arithmeticInProof_14 (x : Fin d → ℤ) : ℤ := x ⬝ᵥ x

def univGcd (x : Fin d → ℤ) : ℤ := Finset.univ.gcd x

def univGcd_2 (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i / univGcd x

def piFinsetIcc_2 (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun x => arithmeticInProof_14 x = n

def arithmeticInProof_42 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := ∑ x ∈ piFinsetIcc_2 d n, ‖a x‖ ^ 2

open Classical in
def arithmeticInProof_49 (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ x₁ ∈ piFinsetIcc_2 d n, ∑ x₂ ∈ piFinsetIcc_2 d n, ∑ x₃ ∈ piFinsetIcc_2 d n, ∑ x₄ ∈ piFinsetIcc_2 d n,
    if R x₁ x₂ x₃ x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0

def ballDetIdentity (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := arithmeticInProof_49 d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄) a

def UnivGcdCondition_5 (u v w : Fin d → ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ arithmeticInProof_14 (univGcd_2 v) ≤ arithmeticInProof_14 (univGcd_2 u) ∧
    arithmeticInProof_14 (univGcd_2 w) ≤ arithmeticInProof_14 (univGcd_2 u)

end Arithmetic.IntegerPointCounting
