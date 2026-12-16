module
public import P.EllipticGaloisImages.IsogenyMultipliers.UEqOne

@[expose] public section

namespace Corollaries

theorem powEqMultipliers {L₁ L₂ : PeriodPair} {ω : ℂ} {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multipliersInProof L₁ L₂)
    (hValueNeZero_43 : β₀ ≠ 0) {N : ℕ} (hN : 0 < N)
    (infinitePlaceInProof_41 : ∀ β ∈ multipliersInProof L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀)
    (τ : ℂ ≃+* ℂ) (hEqInProof_55 : τ ω = ω)
    (hArithmeticActionIff : ∀ β ∈ multipliersInProof L₁ L₂, τ β ∈ multipliersInProof L₁ L₂)
    (hMultipliersMembership_2 : ∀ β ∈ multipliersInProof L₁ L₂, τ.symm β ∈ multipliersInProof L₁ L₂) :
    ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ multipliersInProof L₁ L₂, τ β = u * β := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = τ β₀ / β₀ := ⟨_, rfl⟩
  have hInjectiveDistinct_6 : τ β₀ ≠ 0 := fun h => hValueNeZero_43 (τ.injective (h.trans (map_zero τ).symm))
  have hu0 : u ≠ 0 := hu ▸ div_ne_zero hInjectiveDistinct_6 hValueNeZero_43
  have hDivMulCancelIdentity_4 : τ β₀ = u * β₀ := by rw [hu, div_mul_cancel₀ _ hValueNeZero_43]
  have hAlgebraMapIdentity_9 : ∀ β ∈ multipliersInProof L₁ L₂, τ β = u * β := by
    intro β hβ
    obtain ⟨a, b, hab⟩ := infinitePlaceInProof_41 β hβ
    have h1 := congrArg τ hab
    simp only [map_mul, map_add, map_natCast, map_intCast, hEqInProof_55, hDivMulCancelIdentity_4] at h1
    have inlInr : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_left_cancel₀ inlInr
    linear_combination h1 - u * hab
  have hMultipliersIdentity : ∀ β ∈ multipliersInProof L₁ L₂, u * β ∈ multipliersInProof L₁ L₂ := fun β hβ =>
    hAlgebraMapIdentity_9 β hβ ▸ hArithmeticActionIff β hβ
  have hCoeffAdd : ∀ β ∈ multipliersInProof L₁ L₂, u⁻¹ * β ∈ multipliersInProof L₁ L₂ := by
    intro β hβ
    have hγ := hMultipliersMembership_2 β hβ
    have h1 : β = u * τ.symm β := by rw [← hAlgebraMapIdentity_9 _ hγ, RingEquiv.apply_symm_apply]
    have h2 : u⁻¹ * β = τ.symm β := by
      rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hu0]
      exact h1.symm
    rw [h2]
    exact hγ
  have hnorm : ‖u‖ = 1 := by
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · exact absurd (cEqZero_13 hMultipliersIdentity h hβ₀ hValueNeZero_43) hu0
    · exact h
    · have h' : ‖u⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      exact absurd (cEqZero_13 hCoeffAdd h' hβ₀ hValueNeZero_43) (inv_ne_zero hu0)
  have hconj : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hs : u + u⁻¹ = ((2 * u.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have realInProof_43 : ∀ β ∈ multipliersInProof L₁ L₂, (u + u⁻¹) * β ∈ multipliersInProof L₁ L₂ := fun β hβ => by
    rw [add_mul]
    exact add_mem (hMultipliersIdentity β hβ) (hCoeffAdd β hβ)
  obtain ⟨m, hreImpl⟩ : ∃ m : ℤ, 2 * u.re = m := by
    refine ⟨round (2 * u.re), ?_⟩
    have hc : ∀ β ∈ multipliersInProof L₁ L₂,
        ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β ∈ multipliersInProof L₁ L₂ := by
      intro β hβ
      have h1 : ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β
          = (u + u⁻¹) * β - round (2 * u.re) • β := by
        rw [hs, zsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      exact sub_mem (realInProof_43 β hβ) (zsmul_mem hβ _)
    have hc1 : ‖((2 * u.re - round (2 * u.re) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_round (2 * u.re)
      linarith
    have h0 := Complex.ofReal_eq_zero.1 (cEqZero_13 hc hc1 hβ₀ hValueNeZero_43)
    linarith
  have hm2Impl : |(m : ℝ)| ≤ 2 := by
    rw [← hreImpl, abs_mul, abs_two]
    have := Complex.abs_re_le_norm u
    rw [hnorm] at this
    linarith
  have hlo : -2 ≤ m := by
    have := (abs_le.1 hm2Impl).1
    exact_mod_cast this
  have hhi : m ≤ 2 := by
    have := (abs_le.1 hm2Impl).2
    exact_mod_cast this
  have logbInProof_3 : u ^ 2 - (m : ℂ) * u + 1 = 0 := by
    have hs' : u + u⁻¹ = (m : ℂ) := by
      rw [hs, hreImpl]
      push_cast
      rfl
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination u * hs' - h1
  refine ⟨u, ?_, hAlgebraMapIdentity_9⟩
  interval_cases m
  · push_cast at logbInProof_3
    have h1 : u + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination logbInProof_3)
    rw [eq_neg_of_add_eq_zero_left h1]
    norm_num
  · push_cast at logbInProof_3
    linear_combination (u - 1) * (u ^ 3 + 1) * (u ^ 6 + 1) * logbInProof_3
  · push_cast at logbInProof_3
    linear_combination (u ^ 10 - u ^ 8 + u ^ 6 - u ^ 4 + u ^ 2 - 1) * logbInProof_3
  · push_cast at logbInProof_3
    linear_combination (u + 1) * (u ^ 3 - 1) * (u ^ 6 + 1) * logbInProof_3
  · push_cast at logbInProof_3
    have h1 : u - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination logbInProof_3)
    rw [sub_eq_zero.1 h1]
    norm_num

end Corollaries
