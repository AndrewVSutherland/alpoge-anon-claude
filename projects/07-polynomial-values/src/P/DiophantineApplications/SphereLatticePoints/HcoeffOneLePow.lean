module

public import P.DiophantineApplications.SphereLatticePoints.LiftCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory
open MvPolynomial

namespace CardCondition_50

theorem powBoundInProof_715 {X : ℝ} (hX : 1 ≤ X) (N g : ℕ) :
    (X ^ N) ^ (1 / ((2 * (g + 1) * N : ℕ) + 1 : ℝ)) ≤ X ^ (1 / (2 * (g + 1)) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hX
  have hg : (0 : ℝ) < 2 * ((g : ℝ) + 1) := by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hg]
  nlinarith

theorem powIdentity_752 {X : ℝ} (hX : 1 ≤ X) (g : ℕ) :
    X ^ (1 / (2 * (g + 1)) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ) = X ^ (1 / (g + 1) : ℝ) := by
  rw [← Real.rpow_add (by linarith)]
  congr 1
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  field_simp
  ring

end CardCondition_50

open CardCondition_50 in
theorem hcoeffOneLePow : CardCondition_50 := by
  intro K₀ m N g X S hK hX ⟨D, q, H, φ, hDN, hq, hcoeff, hnot, h0, hH, hS, hSLeUniv⟩
  have hXN : 1 ≤ X ^ N := one_le_pow₀ hX
  have hDn : D ≤ 2 * (g + 1) * N := hDN.trans (Nat.le_mul_of_pos_left N (by omega))
  have ha : 0 ≤ X ^ (1 / (2 * (g + 1)) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hCardEqBy_34 : (S.card : ℝ) ≤ N * (S.image φ).card := by
    have : S.card ≤ N * (S.image φ).card := by
      rw [Finset.card_eq_sum_card_image φ S]
      calc ∑ w ∈ S.image φ, (S.filter fun x => φ x = w).card ≤ ∑ _w ∈ S.image φ, N :=
            Finset.sum_le_sum fun w _ => hSLeUniv w
        _ = N * (S.image φ).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast this
  have hT : ∀ h ∈ H, (((S.image φ).filter fun w => eval w q = h).card : ℝ) ≤
      K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ) := by
    intro h hh
    refine (hK (2 * (g + 1) * N) D hDn (X ^ N) hXN q h _ hq (by rintro rfl; exact h0 hh) hcoeff hnot ?_).trans
      (mul_le_mul_of_nonneg_left (powBoundInProof_715 hX N g) (Nat.cast_nonneg _))
    intro z hz
    obtain ⟨hz1Impl, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz1Impl
    exact ⟨(hS x hx).1, hz2⟩
  have himgImpl : S.image φ ⊆ H.biUnion fun h => (S.image φ).filter fun w => eval w q = h := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_biUnion.2 ⟨_, (hS x hx).2, Finset.mem_filter.2 ⟨hw, rfl⟩⟩
  have himage : ((S.image φ).card : ℝ) ≤ H.card * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ)) := by
    calc ((S.image φ).card : ℝ)
        ≤ ∑ h ∈ H, (((S.image φ).filter fun w => eval w q = h).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card himgImpl).trans Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ H, K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ) := Finset.sum_le_sum hT
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have infinitePlaceInProof_44 : 0 ≤ (K₀ (2 * (g + 1) * N) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) ha
  calc (S.card : ℝ) ≤ N * (S.image φ).card := hCardEqBy_34
    _ ≤ N * (H.card * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left himage (Nat.cast_nonneg N)
    _ ≤ N * ((N * X ^ (1 / (2 * (g + 1)) : ℝ)) * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH infinitePlaceInProof_44) (Nat.cast_nonneg N)
    _ = N * (N * K₀ (2 * (g + 1) * N)) * (X ^ (1 / (2 * (g + 1)) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ)) := by ring
    _ = N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ) := by rw [powIdentity_752 hX g]

end Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory
