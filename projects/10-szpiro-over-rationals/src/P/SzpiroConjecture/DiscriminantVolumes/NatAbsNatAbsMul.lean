module

public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

private theorem coprimeEqMax {u v : ℤ} (hu : u ≠ 0) (hvImpl : 0 < v) (hw : u + v ≠ 0)
    (huv : IsCoprime u v) {p : ℕ × ℕ}
    (hp : p = if 0 < u then (u.natAbs, v.natAbs)
      else if 0 < u + v then ((u + v).natAbs, u.natAbs) else (v.natAbs, (u + v).natAbs)) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      ((p.1 : ℤ) + p.2) = max (max |u| v) |u + v| ∧
      (p.1 : ℤ) * p.2 * (p.1 + p.2) = |u| * v * |u + v| := by
  obtain ⟨a, b, hab⟩ := huv
  split_ifs at hp with h₁ h₂ <;> subst hp
  · refine ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp ⟨a, b, hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_pos h₁, abs_of_pos hvImpl,
        abs_of_pos (by omega : 0 < u + v)]
    omega
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b, a - b, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos h₂]
    · omega
    · ring
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b - a, a, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos hvImpl,
        abs_of_neg (by omega : u + v < 0)]
    · omega
    · ring

theorem natAbsNatAbsMul : NatAbsCoprimeCondition := by
  intro A B hA hB hD
  have h4 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have memComplSingletonIff_3 : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hg : 0 < gcdNatAbs A B := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hgzImpl : (0 : ℤ) < gcdNatAbs A B := by exact_mod_cast hg
  have hdA : (gcdNatAbs A B : ℤ) ∣ 4 * A ^ 3 := Int.natCast_dvd.mpr (h4 ▸ Nat.gcd_dvd_left _ _)
  have hdB : (gcdNatAbs A B : ℤ) ∣ 27 * B ^ 2 := Int.natCast_dvd.mpr (memComplSingletonIff_3 ▸ Nat.gcd_dvd_right _ _)
  have hu : corollariesInProof_55 A B * gcdNatAbs A B = 4 * A ^ 3 := Int.ediv_mul_cancel hdA
  have hvImpl : corollariesInProof_58 A B * gcdNatAbs A B = 27 * B ^ 2 := Int.ediv_mul_cancel hdB
  have hw : (corollariesInProof_55 A B + corollariesInProof_58 A B) * gcdNatAbs A B = negCubicDiscr A B := by
    rw [add_mul, hu, hvImpl, negCubicDiscr]
  have hcop : IsCoprime (corollariesInProof_55 A B) (corollariesInProof_58 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, corollariesInProof_55, corollariesInProof_58, Int.gcd_div hdA hdB, Int.gcd, h4, memComplSingletonIff_3,
      Int.natAbs_natCast]
    exact Nat.div_self hg
  have hB2 : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (pow_ne_zero 2 hB).symm
  have hValuationEqZeroLtIff_3 : 0 < corollariesInProof_58 A B := by nlinarith
  have hu0 : corollariesInProof_55 A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hu
    exact hA (by simpa using hu.symm)
  have hw0 : corollariesInProof_55 A B + corollariesInProof_58 A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hw
    exact hD hw.symm
  obtain ⟨ha, hb, hab, hsum, hprodImpl⟩ := coprimeEqMax (p := natAbsInProof_7 A B) hu0 hValuationEqZeroLtIff_3 hw0 hcop rfl
  have euImpl : |corollariesInProof_55 A B| * gcdNatAbs A B = 4 * |A| ^ 3 := by
    rw [← abs_of_pos hgzImpl, ← abs_mul, hu, abs_mul, abs_pow]
    norm_num
  have ev : corollariesInProof_58 A B * gcdNatAbs A B = 27 * |B| ^ 2 := by rw [hvImpl, sq_abs]
  have vAddRingChar : |corollariesInProof_55 A B + corollariesInProof_58 A B| * gcdNatAbs A B = |negCubicDiscr A B| := by
    rw [← abs_of_pos hgzImpl, ← abs_mul, hw]
  refine ⟨ha, hb, hab, ?_, ?_⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;> push_cast
  · rw [hsum, max_mul_of_nonneg _ _ hgzImpl.le, max_mul_of_nonneg _ _ hgzImpl.le, euImpl, ev, vAddRingChar]
  · calc _ = (|corollariesInProof_55 A B| * gcdNatAbs A B) * (corollariesInProof_58 A B * gcdNatAbs A B) *
          (|corollariesInProof_55 A B + corollariesInProof_58 A B| * gcdNatAbs A B) := by rw [hprodImpl]; ring
      _ = _ := by rw [euImpl, ev, vAddRingChar]

end Corollaries.ConductorCountBounds
