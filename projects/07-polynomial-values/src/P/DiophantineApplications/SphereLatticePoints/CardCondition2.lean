module
public import P.DiophantineApplications.SphereLatticePoints.ExpConditionCondition
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

public section

namespace Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition

namespace CardCondition_45

open Arithmetic.IntegerPointCounting Finset

private def piFinsetFilter (n : ℕ) (v : Fin 4 → ℤ) : ℕ :=
  ((piFinsetIcc_2 4 n ×ˢ piFinsetIcc_2 4 n).filter fun q => q.1 + q.2 = v).card

private def imageInProof_19 (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (piFinsetIcc_2 4 n ×ˢ piFinsetIcc_2 4 n).image fun q => q.1 + q.2

private theorem imageEqSum (n : ℕ) :
    ∑ v ∈ imageInProof_19 n, piFinsetFilter n v ^ 2 =
      ∑ p ∈ piFinsetIcc_2 4 n ×ˢ piFinsetIcc_2 4 n, piFinsetFilter n (p.1 + p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (t := imageInProof_19 n) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, smul_eq_mul, sq]
  rfl

private theorem imageIdentity_12 (n : ℕ) :
    ballDetIdentity 4 n (fun _ => 1) = ((∑ v ∈ imageInProof_19 n, piFinsetFilter n v ^ 2 : ℕ) : ℝ) := by
  rw [imageEqSum]
  simp only [ballDetIdentity, arithmeticInProof_49, norm_one, mul_one, piFinsetFilter, card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ =>
    sum_congr rfl fun x₄ _ => ?_
  by_cases h : x₁ + x₂ = x₃ + x₄ <;> simp [h, eq_comm]

private theorem cardEqImage (n : ℕ) :
    (piFinsetIcc_2 4 n).card ^ 2 = ∑ v ∈ imageInProof_19 n, piFinsetFilter n v := by
  rw [sq, ← card_product]
  exact card_eq_sum_card_image _ _

private theorem natAbsLeSqrt {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ piFinsetIcc_2 4 n) (i : Fin 4) :
    (x i).natAbs ≤ Nat.sqrt n := by
  have h : x i * x i ≤ (n : ℤ) := by
    rw [← (mem_filter.1 hx).2, arithmeticInProof_14, dotProduct]
    exact single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  have h' : (((x i).natAbs * (x i).natAbs : ℕ) : ℤ) ≤ n := by
    push_cast
    rw [abs_mul_abs_self]
    exact h
  exact Nat.le_sqrt.2 (by exact_mod_cast h')

private theorem imageLeSqrt (n : ℕ) : (imageInProof_19 n).card ≤ (4 * Nat.sqrt n + 1) ^ 4 := by
  have hsub : imageInProof_19 n ⊆ Fintype.piFinset fun _ : Fin 4 =>
      Icc (-(2 * (Nat.sqrt n : ℤ))) (2 * Nat.sqrt n) := by
    intro v hvImpl
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hvImpl
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    dsimp only at hx hy
    rw [Fintype.mem_piFinset]
    intro i
    have h₁ := natAbsLeSqrt hx i
    have h₂ := natAbsLeSqrt hy i
    simp only [Pi.add_apply, mem_Icc]
    omega
  calc (imageInProof_19 n).card ≤ _ := card_le_card hsub
    _ = (4 * Nat.sqrt n + 1) ^ 4 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega

private theorem derivIdealSheafIterate_pow_le (n : ℕ) (hn : 1 ≤ n) : (4 * Nat.sqrt n + 1) ^ 4 ≤ 625 * n ^ 2 := by
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h3 : (4 * Nat.sqrt n + 1) ^ 2 ≤ 25 * n := by nlinarith
  calc (4 * Nat.sqrt n + 1) ^ 4 = ((4 * Nat.sqrt n + 1) ^ 2) ^ 2 := by ring
    _ ≤ (25 * n) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 625 * n ^ 2 := by ring

end CardCondition_45

open CardCondition_45 Finset in
theorem cardCondition_45 : CardCondition_45 := by
  intro n hn
  have hcs : ((piFinsetIcc_2 4 n).card ^ 2) ^ 2 ≤ (imageInProof_19 n).card * ∑ v ∈ imageInProof_19 n, piFinsetFilter n v ^ 2 := by
    rw [cardEqImage]
    exact sq_sum_le_card_mul_sum_sq
  have hnatImpl : (piFinsetIcc_2 4 n).card ^ 4 ≤ 625 * n ^ 2 * ∑ v ∈ imageInProof_19 n, piFinsetFilter n v ^ 2 := by
    calc (piFinsetIcc_2 4 n).card ^ 4 = ((piFinsetIcc_2 4 n).card ^ 2) ^ 2 := by ring
      _ ≤ _ := hcs
      _ ≤ 625 * n ^ 2 * ∑ v ∈ imageInProof_19 n, piFinsetFilter n v ^ 2 :=
        Nat.mul_le_mul_right _ ((imageLeSqrt n).trans (derivIdealSheafIterate_pow_le n hn))
  rw [imageIdentity_12]
  exact_mod_cast hnatImpl

end Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
