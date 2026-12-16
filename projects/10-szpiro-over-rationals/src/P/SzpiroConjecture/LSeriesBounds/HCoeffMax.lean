module
public import P.SzpiroConjecture.LSeriesBounds.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real CongruenceSubgroup

private theorem castRingHomEqMax (W : WeierstrassCurve ℤ) :
    maxInProof_4 (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [maxInProof_4, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem maxPos_8 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < maxInProof_4 (W.map (Int.castRingHom ℂ)) := by
  rw [castRingHomEqMax]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom]
  by_cases h4 : W.c₄ = 0
  · have h6Impl : W.c₆ ≠ 0 := by
      intro h6Impl
      apply hΔ
      have h := W.c_relation
      rw [h4, h6Impl] at h
      norm_num at h
      exact h
    have hMulLeOne_2 : (W.c₆ : ℝ) ≠ 0 := by exact_mod_cast h6Impl
    exact lt_max_of_lt_right (by positivity)
  · have h4Impl : (W.c₄ : ℝ) ≠ 0 := by exact_mod_cast h4
    exact lt_max_of_lt_left (pow_pos     (abs_pos.mpr h4Impl) 3)

private theorem maxBound_45 (hRP : WeierstrassCurveMaxCondition) (hSP : WeierstrassCurvePeriodPairCondition_3)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} (hΔ : W.Δ ≠ 0)
    (hL : CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L) {Ω : ℝ}
    (mvPowerSeriesPderiv : Ω = twoCubicInProof (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) :
    1 / 3 ≤ maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω := by
  have hSPos := maxPos_8 W hΔ
  set S := maxInProof_4 (W.map (Int.castRingHom ℂ)) with hS
  have oneLeExpExp : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hSPos _
  have hneg : S ^ (-(1 / 12 : ℝ)) = (S ^ (1 / 12 : ℝ))⁻¹ := Real.rpow_neg hSPos.le _
  have hlowImpl : 1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹ ≤ Ω := by
    rcases mvPowerSeriesPderiv with rfl | ⟨ω, hω, hValueNeZero_18, rfl⟩
    · have hAevalEqInr : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ]
        simpa using hΔ
      have h := hRP _ hAevalEqInr
      rwa [← castRingHomEqMax W, ← hS, hneg] at h
    · have h := hSP _ L hL ω hω hValueNeZero_18
      rw [hneg] at h
      have hinv : 0 ≤ (S ^ (1 / 12 : ℝ))⁻¹ := inv_nonneg.mpr oneLeExpExp.le
      linarith
  calc (1 / 3 : ℝ) = S ^ (1 / 12 : ℝ) * (1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹) := by
        rw [mul_left_comm, mul_inv_cancel₀ oneLeExpExp.ne', mul_one]
    _ ≤ S ^ (1 / 12 : ℝ) * Ω := mul_le_mul_of_nonneg_left hlowImpl oneLeExpExp.le

theorem hCoeffMax : CorollariesCondition_253 := by
  intro hCoeffInProof_10 hCoeff hCoeffInProof_15 hRP hSP r δ hδ
  obtain ⟨C, hC⟩ := hCoeffInProof_15 r δ hδ
  refine ⟨3 * max C 0, ?_⟩
  intro W L M f G θ hCoeffInProof_9 hG hadm Ω mvPowerSeriesPderiv
  obtain ⟨hΔ, hminImpl, hL, hM, hf⟩ := hCoeffInProof_9
  have hE := hCoeffInProof_10 W hΔ hminImpl
  have hbound := hC M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hadm
  have hMvPolynomialGt := maxBound_45 hRP hSP hΔ hL mvPowerSeriesPderiv
  have hPowEqRpowNonneg_3 : 0 ≤ (M : ℝ) ^ (θ + δ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hK : 0 ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) hPowEqRpowNonneg_3
  calc ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ) := hbound
    _ ≤ max C 0 * (M : ℝ) ^ (θ + δ) := mul_le_mul_of_nonneg_right (le_max_left C 0) hPowEqRpowNonneg_3
    _ = 3 * max C 0 * (M : ℝ) ^ (θ + δ) * (1 / 3) := by ring
    _ ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) *
          (maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω) :=
        mul_le_mul_of_nonneg_left hMvPolynomialGt hK
    _ = _ := by ring

end Corollaries
