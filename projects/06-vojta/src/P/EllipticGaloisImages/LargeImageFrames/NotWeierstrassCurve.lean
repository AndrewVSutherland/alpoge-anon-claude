module
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormIdentity
public import P.EllipticGaloisImages.QExpansionPrinciple.UpperHalfPlaneIdentity
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane

theorem modularFormEqZero_3 : ModularForm.E₆ UpperHalfPlane.I = 0 := by
  have h := subEqModularForm UpperHalfPlane.I
  rw [upperHalfPlaneIdentity, sub_self, eq_comm, div_eq_zero_iff] at h
  rcases h with h | h
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  · exact absurd h (ModularForm.discriminant_ne_zero _)

theorem modularFormNeZero_2 : ModularForm.E₄ UpperHalfPlane.I ≠ 0 := by
  intro h
  have h1 := upperHalfPlaneIdentity
  rw [modularFormDiscriminant, h] at h1
  norm_num at h1

theorem notWeierstrassCurve : ¬ PeriodPairLatticeCondition_2 (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) := by
  intro h
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / 48 with hc
  have hc0 : c ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hc]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) modularFormNeZero_2)
      (by norm_num)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := periodPair_10 UpperHalfPlane.I μ hμ0 with hL
  have hper : CorollariesCondition_2
      ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).map (algebraMap ℚ ℂ)) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, modularFormIdentity, WeierstrassCurve.map_c₄, hμ, hc]
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hE := modularFormNeZero_2
      push_cast
      field_simp
      norm_num
    · rw [hL, modularFormIdentity_2, WeierstrassCurve.map_c₆, modularFormEqZero_3]
      simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨n, hn⟩ := h (algebraMap ℚ ℂ) L hper Complex.I hmul
  have himImpl := congrArg Complex.im hn
  simp at himImpl

end Corollaries
