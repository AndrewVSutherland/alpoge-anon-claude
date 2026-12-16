module
public import P.SzpiroConjecture.ModularParametrization.WeierstrassCurveCuspFormCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace CorollariesCondition_270

theorem logLePow_14 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → log (2 * x) ^ 2 ≤ K * x ^ ε := by
  refine ⟨2 ^ ε * (2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have hMulMemLattice : 0 < 2 * x := by linarith
  have differentiableOnEqExp : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div hMulMemLattice.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add hMulMemLattice, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ differentiableOnEqExp h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp

theorem maxPos_2 {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < maxInProof_4 (W.map (Int.castRingHom ℂ)) := by
  unfold maxInProof_4
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  by_contra h
  have h4Impl : W.c₄ = 0 := by
    by_contra hNeInProof
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₄‖ := norm_pos_iff.mpr (by simpa using hNeInProof)
    exact h ((pow_pos h0 3).trans_le (le_max_left _ _))
  have hMulLeOne_2 : W.c₆ = 0 := by
    by_contra hNeInProof
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₆‖ := norm_pos_iff.mpr (by simpa using hNeInProof)
    exact h ((pow_pos h0 2).trans_le (le_max_right _ _))
  have hrel := W.c_relation
  rw [h4Impl, hMulLeOne_2] at hrel
  apply hΔ
  omega

theorem maxBound_98 (W : WeierstrassCurve ℤ) :
    maxInProof_4 (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold maxInProof_4
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

end CorollariesCondition_270

open CorollariesCondition_270

theorem maxInProof_62 : CorollariesCondition_270 := by
  intro hLE hCB hcoeffInProof_4 hML valuationSubringInProof_116 logHeightInProof_8 hcoeffInProof_5 hBallMembership_3 δ hδ
  obtain ⟨C₁, hC₁⟩ := hML
  obtain ⟨C₂, hC₂⟩ := logHeightInProof_8 (δ / 3) (by positivity)
  obtain ⟨C₃, hValuePos_31⟩ := hBallMembership_3 (2 * δ) (by positivity)
  obtain ⟨K, hK0, hK⟩ := logLePow_14 (ε := δ / 3) (by positivity)
  refine ⟨8 * π ^ 2 * (C₁ ^ 2 * K) * max C₂ 0 * max C₃ 1 ^ (1 / 6 : ℝ), ?_⟩
  rintro W L M f ⟨hΔ, hminImpl, hper, hM, hcoeff⟩
  have hE := hLE W hΔ hminImpl
  have hN := hcoeffInProof_4 W M f _ hΔ hE hcoeff
  obtain ⟨c, hc1, hcCImpl, hcP⟩ := hC₁ W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, hDle⟩ := valuationSubringInProof_116 M f _ c L hM hc1 (by simp [hE.2.1]) hcoeff hcP
  refine ⟨c, D, hc1, hcP, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0Impl : (0 : ℝ) < M := by linarith
  have hc : (c : ℝ) ^ 2 ≤ C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3) := by
    calc (c : ℝ) ^ 2 ≤ (C₁ * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) hcCImpl 2
      _ = C₁ ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (K * (M : ℝ) ^ (δ / 3)) := mul_le_mul_of_nonneg_left (hK _ hMr) (sq_nonneg _)
      _ = _ := by ring
  have hP : modularGroupOut f ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) :=
    (hC₂ M f _ hM hcoeff (hCB W _ hE)).trans (by gcongr; exact le_max_left _ _)
  set S := maxInProof_4 (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < S := maxPos_2 hΔ
  have hNM : (corollariesInProof_3 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have hSLeMul : S ≤ max C₃ 1 * (corollariesInProof_3 W : ℝ) ^ (6 + 2 * δ) :=
    (maxBound_98 W).trans ((hValuePos_31 W hΔ hminImpl).trans (by gcongr; exact le_max_left _ _))
  have hPowBound_77 : S ^ (1 / 6 : ℝ) ≤ max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    calc S ^ (1 / 6 : ℝ) ≤ (max C₃ 1 * (corollariesInProof_3 W : ℝ) ^ (6 + 2 * δ)) ^ (1 / 6 : ℝ) := by
          gcongr
      _ = max C₃ 1 ^ (1 / 6 : ℝ) * (corollariesInProof_3 W : ℝ) ^ (1 + δ / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr
  have hA := hcoeffInProof_5 _ L hper
  have hSPos : 0 < S ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have hPowEqRpowPosOfPos_4 : 0 < S ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have hToRealEqENNReal : 0 < starRingEndInProof L := by linarith
  have hA1 : 1 ≤ 2 * S ^ (1 / 6 : ℝ) * starRingEndInProof L := by
    have hinv : S ^ (1 / 6 : ℝ) * S ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * starRingEndInProof L ≤
      4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by
    have hY : 0 ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) := by
      have := le_max_right C₂ 0
      positivity
    calc (D : ℝ) * starRingEndInProof L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f := hDle
      _ ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have hpowImpl : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add hM0Impl, ← Real.rpow_add hM0Impl]
    ring_nf
  calc (D : ℝ) ≤ D * (2 * S ^ (1 / 6 : ℝ) * starRingEndInProof L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * S ^ (1 / 6 : ℝ) * (D * starRingEndInProof L) := by ring
    _ ≤ 2 * (max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (by positivity) (by positivity)
    _ = _ := by
      rw [← hpowImpl]
      ring

end Corollaries
