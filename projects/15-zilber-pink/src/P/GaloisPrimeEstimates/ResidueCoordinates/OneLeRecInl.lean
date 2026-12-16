module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
namespace EquivFunApplyExtElemTheory

theorem cardLePow_2 {c R recInl N : ℝ} {d Ω t q MvPolynomialIsHomogeneousCondition_2 : ℕ} (hc : 1 ≤ c) (hd : (d : ℝ) ≤ c) (hR : 1 ≤ R) (idealAbsNorm_16 : 1 ≤ recInl)
    (hN : 0 < N) (ht : c * recInl ≤ t) (ht' : (t : ℝ) < c * recInl + 1) (hMulStrictBound_3 : 2 * t < Ω) (hq : 0 < q)
    (hDn : 0 < MvPolynomialIsHomogeneousCondition_2) :
    (d : ℝ) * ⌊c ^ 3 * R * MvPolynomialIsHomogeneousCondition_2⌋₊ / q + 2 * c ^ 4 * R * (Ω + t + 1) / MvPolynomialIsHomogeneousCondition_2 +
        (1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N)) ≤
      10 * c ^ 5 * (R * MvPolynomialIsHomogeneousCondition_2 / q + R * ((Ω : ℝ) + recInl) / MvPolynomialIsHomogeneousCondition_2 + recInl / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hR0Impl : (0 : ℝ) < R := by linarith
  have hRecInlEqCastNonneg : (0 : ℝ) < recInl := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hSubtypeIdentity_6 : (0 : ℝ) < MvPolynomialIsHomogeneousCondition_2 := by exact_mod_cast hDn
  have hMulIdentity_158 : (2 : ℝ) * t < Ω := by exact_mod_cast hMulStrictBound_3
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hValuePos_34 : (0 : ℝ) < Ω := by linarith
  have hc4Impl : c ^ 4 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have hc2Impl : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have complexInProof_9 : (0 : ℝ) < c ^ 5 := pow_pos hc0 5
  have hCardEqMul_2 : 1 ≤ c * recInl := by nlinarith
  have h1 : (d : ℝ) * ⌊c ^ 3 * R * MvPolynomialIsHomogeneousCondition_2⌋₊ / q ≤ 10 * c ^ 5 * (R * MvPolynomialIsHomogeneousCondition_2 / q) := by
    rw [show 10 * c ^ 5 * (R * MvPolynomialIsHomogeneousCondition_2 / q) = 10 * c ^ 5 * (R * MvPolynomialIsHomogeneousCondition_2) / q by ring]
    gcongr ?_ / _
    have hfl : (⌊c ^ 3 * R * MvPolynomialIsHomogeneousCondition_2⌋₊ : ℝ) ≤ c ^ 3 * R * MvPolynomialIsHomogeneousCondition_2 := Nat.floor_le (by positivity)
    have hRD : (0 : ℝ) < R * MvPolynomialIsHomogeneousCondition_2 := mul_pos hR0Impl hSubtypeIdentity_6
    calc (d : ℝ) * ⌊c ^ 3 * R * MvPolynomialIsHomogeneousCondition_2⌋₊ ≤ c * (c ^ 3 * R * MvPolynomialIsHomogeneousCondition_2) :=
          mul_le_mul hd hfl (Nat.cast_nonneg _) hc0.le
      _ = c ^ 4 * (R * MvPolynomialIsHomogeneousCondition_2) := by ring
      _ ≤ 10 * c ^ 5 * (R * MvPolynomialIsHomogeneousCondition_2) := mul_le_mul_of_nonneg_right (by linarith) hRD.le
  have h2 : 2 * c ^ 4 * R * (Ω + t + 1) / MvPolynomialIsHomogeneousCondition_2 ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + recInl) / MvPolynomialIsHomogeneousCondition_2) := by
    rw [show 10 * c ^ 5 * (R * ((Ω : ℝ) + recInl) / MvPolynomialIsHomogeneousCondition_2) = 10 * c ^ 5 * R * ((Ω : ℝ) + recInl) / MvPolynomialIsHomogeneousCondition_2 by ring]
    gcongr ?_ / _
    have hA : (Ω : ℝ) + t + 1 ≤ c * (Ω + 3 * recInl) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hValuePos_34.le]
    have hB : (0 : ℝ) ≤ c ^ 5 * R * (8 * Ω + 4 * recInl) := by positivity
    calc 2 * c ^ 4 * R * ((Ω : ℝ) + t + 1) ≤ 2 * c ^ 4 * R * (c * (Ω + 3 * recInl)) := by gcongr
      _ = 2 * c ^ 5 * R * (Ω + 3 * recInl) := by ring
      _ ≤ 10 * c ^ 5 * R * ((Ω : ℝ) + recInl) := by nlinarith [hB]
  have h3 : 1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) ≤
      10 * c ^ 5 * (recInl / Ω) := by
    have hpos : (0 : ℝ) < Ω + 2 * t := by linarith
    have ha : (0 : ℝ) < ((Ω : ℝ) + 2 * t) ^ d / N := by positivity
    have hs : ((Ω : ℝ) - 2 * t) ^ d / N ≤ (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) := Nat.le_ceil _
    have hx : (1 : ℝ) + -(4 * t / ((Ω : ℝ) + 2 * t)) = ((Ω : ℝ) - 2 * t) / ((Ω : ℝ) + 2 * t) := by
      rw [eq_div_iff hpos.ne', add_mul, neg_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    have infinitePlaceInProof_41 : ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) =
        (1 + -(4 * t / ((Ω : ℝ) + 2 * t))) ^ d := by
      rw [hx, div_pow, div_div_div_cancel_right₀ hN.ne']
    have hm2Impl : (-2 : ℝ) ≤ -(4 * t / ((Ω : ℝ) + 2 * t)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hpos]
      linarith
    have hb := one_add_mul_le_pow hm2Impl d
    have hsa : 1 + (d : ℝ) * -(4 * t / ((Ω : ℝ) + 2 * t)) ≤
        (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) := by
      calc _ ≤ _ := hb
        _ = ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) := infinitePlaceInProof_41.symm
        _ ≤ _ := by gcongr
    rw [mul_neg] at hsa
    have h4 : 4 * t / ((Ω : ℝ) + 2 * t) * Ω ≤ 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have hdt : (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) ≤ 8 * c ^ 2 * recInl / Ω := by
      rw [le_div_iff₀ hValuePos_34]
      have hc1 : c * 1 ≤ c * (c * recInl) := mul_le_mul_of_nonneg_left hCardEqMul_2 hc0.le
      have hct : c * t ≤ c * (c * recInl + 1) := mul_le_mul_of_nonneg_left ht'.le hc0.le
      calc (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) * Ω = d * (4 * t / ((Ω : ℝ) + 2 * t) * Ω) := by ring
        _ ≤ c * (4 * t) := mul_le_mul hd h4 (by positivity) hc0.le
        _ ≤ 8 * c ^ 2 * recInl := by nlinarith
    have hfin : 8 * c ^ 2 * recInl / Ω ≤ 10 * c ^ 5 * (recInl / Ω) := by
      rw [show 10 * c ^ 5 * (recInl / Ω) = 10 * c ^ 5 * recInl / Ω by ring]
      gcongr ?_ / _
      nlinarith [mul_le_mul_of_nonneg_right hc2Impl hRecInlEqCastNonneg.le]
    linarith
  calc _ ≤ 10 * c ^ 5 * (R * MvPolynomialIsHomogeneousCondition_2 / q) + 10 * c ^ 5 * (R * ((Ω : ℝ) + recInl) / MvPolynomialIsHomogeneousCondition_2) +
        10 * c ^ 5 * (recInl / Ω) := by linarith
    _ = _ := by ring

theorem oneLeRecInl {c R recInl : ℝ} {Ω t q MvPolynomialIsHomogeneousCondition_2 : ℕ} (hc : 1 ≤ c) (hR : 0 ≤ R) (idealAbsNorm_16 : 1 ≤ recInl)
    (ht' : (t : ℝ) < c * recInl + 1) (mvPowerSeriesPderiv : 1 ≤ Ω) (hMulStrictBound_3 : Ω ≤ 2 * t) (hq : 0 < q) (hDn : 0 < MvPolynomialIsHomogeneousCondition_2) :
    1 ≤ 10 * c ^ 5 * (R * MvPolynomialIsHomogeneousCondition_2 / q + R * ((Ω : ℝ) + recInl) / MvPolynomialIsHomogeneousCondition_2 + recInl / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hRecInlEqCastNonneg : (0 : ℝ) < recInl := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hSubtypeIdentity_6 : (0 : ℝ) < MvPolynomialIsHomogeneousCondition_2 := by exact_mod_cast hDn
  have hValuePos_34 : (0 : ℝ) < Ω := by exact_mod_cast mvPowerSeriesPderiv
  have isSymmInProof_34 : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast hMulStrictBound_3
  have hCardEqMul_2 : 1 ≤ c * recInl := by nlinarith
  have complexInProof_9 : c ≤ c ^ 5 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 5 by norm_num)
  have hRecInlEqMulLeMulOfNonnegRight : c * recInl ≤ c ^ 5 * recInl := mul_le_mul_of_nonneg_right complexInProof_9 hRecInlEqCastNonneg.le
  have hExpEqLeTrans_2 : (Ω : ℝ) ≤ 10 * c ^ 5 * recInl := by linarith
  have hmainImpl : 1 ≤ 10 * c ^ 5 * (recInl / Ω) := by
    rw [show 10 * c ^ 5 * (recInl / Ω) = 10 * c ^ 5 * recInl / Ω by ring, le_div_iff₀ hValuePos_34]
    linarith
  have hA : (0 : ℝ) ≤ R * MvPolynomialIsHomogeneousCondition_2 / q := by positivity
  have hB : (0 : ℝ) ≤ R * ((Ω : ℝ) + recInl) / MvPolynomialIsHomogeneousCondition_2 := by positivity
  calc (1 : ℝ) ≤ 10 * c ^ 5 * (recInl / Ω) := hmainImpl
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end EquivFunApplyExtElemTheory
end ZeroFreeHalfPlane.Field
