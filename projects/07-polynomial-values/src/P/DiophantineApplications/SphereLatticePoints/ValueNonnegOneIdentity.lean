module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

namespace UnivGcdCondition_8

variable {d : ℕ}

theorem valueNonneg_318 (x : Fin d → ℤ) : 0 ≤ univGcd x :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := Finset.univ) (f := x))

theorem gcdDvdMemUnivDvd (x : Fin d → ℤ) (i : Fin d) : univGcd x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem iffUnfoldGcdEqZeroIff (x : Fin d → ℤ) : univGcd x = 0 ↔ x = 0 := by
  unfold univGcd
  rw [Finset.gcd_eq_zero_iff, funext_iff]
  simp

theorem xIdentity_182 (x : Fin d → ℤ) : x = univGcd x • univGcd_2 x := by
  funext i
  simp only [univGcd_2, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (gcdDvdMemUnivDvd x i)).symm

theorem oneIdentity_472 {x : Fin d → ℤ} (hx : x ≠ 0) : univGcd (univGcd_2 x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem dvdAntisymmValueNonnegEq (x : Fin d → ℤ) : univGcd (-x) = univGcd x := by
  apply Int.dvd_antisymm (valueNonneg_318 _) (valueNonneg_318 _)
  · exact Finset.dvd_gcd fun i _ => by simpa using gcdDvdMemUnivDvd (-x) i
  · exact Finset.dvd_gcd fun i _ => by simpa using (gcdDvdMemUnivDvd x i).neg_right

theorem negApplyNegEdivOfDvdEq (x : Fin d → ℤ) : univGcd_2 (-x) = -univGcd_2 x := by
  funext i
  simp only [univGcd_2, dvdAntisymmValueNonnegEq, Pi.neg_apply]
  exact Int.neg_ediv_of_dvd (gcdDvdMemUnivDvd x i)

theorem mulIdentity_864 (x y : Fin d → ℤ) : x ⬝ᵥ y = univGcd x * (univGcd_2 x ⬝ᵥ y) := by
  conv_lhs => rw [xIdentity_182 x]
  rw [smul_dotProduct, smul_eq_mul]

theorem valueNonneg_408 (x : Fin d → ℤ) : 0 ≤ arithmeticInProof_14 x := by
  unfold arithmeticInProof_14 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem powIdentity_888 (x : Fin d → ℤ) : arithmeticInProof_14 x = univGcd x ^ 2 * arithmeticInProof_14 (univGcd_2 x) := by
  unfold arithmeticInProof_14
  conv_lhs => rw [xIdentity_182 x]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

end UnivGcdCondition_8

open UnivGcdCondition_8 in
theorem valueNonnegOneIdentity : UnivGcdCondition_8 := by
  intro d x y
  refine ⟨valueNonneg_318 x, gcdDvdMemUnivDvd x, fun hx => ⟨?_, oneIdentity_472 hx⟩,
    xIdentity_182 x, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (valueNonneg_318 x) fun h => hx ((iffUnfoldGcdEqZeroIff x).1 h.symm)
  · rw [negApplyNegEdivOfDvdEq]
    simp [arithmeticInProof_14]
  · rw [mulIdentity_864, mul_eq_zero, iffUnfoldGcdEqZeroIff, or_comm]
  · rcases eq_or_ne x 0 with hx | hx
    · have h0 : univGcd_2 x = 0 := by
        funext i
        simp [univGcd_2, hx]
      rw [h0, hx]
    · have hg : 1 ≤ univGcd x := lt_of_le_of_ne (valueNonneg_318 x)
        (fun h => hx ((iffUnfoldGcdEqZeroIff x).1 h.symm))
      rw [powIdentity_888 x]
      have hp := valueNonneg_408 (univGcd_2 x)
      have : 1 ≤ univGcd x ^ 2 := one_le_pow₀ hg
      nlinarith

end Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3
