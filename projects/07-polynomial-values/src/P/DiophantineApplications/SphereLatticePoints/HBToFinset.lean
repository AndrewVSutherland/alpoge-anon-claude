module
public import P.DiophantineApplications.SphereLatticePoints.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MulSelfNonnegGcdDvdTheory
open Arithmetic.IntegerPointCounting Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

namespace NcardConditionCondition_6

theorem powBoundInProof_1168 (x : Fin 4 → ℤ) (i : Fin 4) : x i ^ 2 ≤ arithmeticInProof_14 x := by
  unfold arithmeticInProof_14 dotProduct
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

theorem sqrtAbsLeSqrt {B : ℕ} {x : Fin 4 → ℤ} (h : arithmeticInProof_14 x ≤ B) (i : Fin 4) :
    |(x i : ℝ)| ≤ Real.sqrt B := by
  apply Real.abs_le_sqrt
  exact_mod_cast (powBoundInProof_1168 x i).trans h

theorem yIdentity_90 (y : Fin 4 → ℤ) : y = univGcd y • univGcd_2 y := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, univGcd_2]
  exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm

theorem ncardLeC_2 {S : Set (Fin 4 → ℤ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ hS : S.Finite, (hS.toFinset.card : ℝ) ≤ c) : (S.ncard : ℝ) ≤ c := by
  by_cases hS : S.Finite
  · rw [Set.ncard_eq_toFinset_card S hS]
    exact h hS
  · rw [Set.Infinite.ncard hS]
    simpa using hc

theorem sqrtLePow_15 {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 1 ≤ B) :
    Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) ≤ B ^ ε := by
  have hn : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℕ) + 1 := by positivity
  have hexpImpl : 1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ) ≤ ε := by
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at hn
    nlinarith
  have hsq : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ))
      ≤ B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by positivity)
    _ ≤ B ^ ε := Real.rpow_le_rpow_of_exponent_le hB hexpImpl

end NcardConditionCondition_6

open NcardConditionCondition_6 in
theorem hBToFinset : NcardConditionCondition_6 := by
  intro K hK ε hε B e z hB he heB hBBound_8
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine ncardLeC_2 (by positivity) fun hS => ?_
  rcases hS.toFinset.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, -, h₁, h₂, -, -, -⟩ := hS.mem_toFinset.mp hy₀
  have hValueEqZero_24 : e ⬝ᵥ z = 0 := by
    have : e ⬝ᵥ z = e ⬝ᵥ y₀ + e ⬝ᵥ (z - y₀) := by rw [← dotProduct_add, add_sub_cancel]
    rw [this, h₁, h₂, add_zero]
  have hX : (1 : ℝ) ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB'
  have hT := hK ⌈1 / ε⌉₊ (Real.sqrt B) hX e z hS.toFinset he hValueEqZero_24
    (fun i => ⟨sqrtAbsLeSqrt heB i, sqrtAbsLeSqrt hBBound_8 i⟩) (fun y hy => by
      obtain ⟨-, -, hy₁, -, hOneStrictBound_7, lamInProof_117, -⟩ := hS.mem_toFinset.mp hy
      exact ⟨hy₁, hOneStrictBound_7, univGcd y, univGcd_2 y, yIdentity_90 y, lamInProof_117⟩)
  exact hT.trans (mul_le_mul_of_nonneg_left (sqrtLePow_15 hε hB') (Nat.cast_nonneg _))

end Arithmetic.IntegerPointCounting.MulSelfNonnegGcdDvdTheory
