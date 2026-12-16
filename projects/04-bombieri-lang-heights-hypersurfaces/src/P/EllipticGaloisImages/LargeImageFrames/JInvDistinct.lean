module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormIdentity
public import P.EllipticGaloisImages.QExpansionPrinciple.UpperHalfPlaneIdentity
public import P.EllipticGaloisImages.LargeImageFrames.NotWeierstrassCurve

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField

private lemma modularFormEqZero_5 : ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
  have h := upperHalfPlaneEqZero
  rw [modularFormDiscriminant, div_eq_zero_iff] at h
  exact pow_eq_zero_iff three_ne_zero |>.mp (h.resolve_right (ModularForm.discriminant_ne_zero _))

private lemma modularFormNeZero_4 : ModularForm.E₆ UpperHalfPlane.ρ ≠ 0 := by
  intro h
  have h1 := subEqModularForm UpperHalfPlane.ρ
  rw [upperHalfPlaneEqZero, h] at h1
  norm_num at h1

theorem jInvNeZero {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : PeriodPairLatticeCondition_2 W) : jInv W ≠ 0 := by
  intro hj
  have hc₄ : W.c₄ = 0 := by
    rw [jInv, div_eq_zero_iff] at hj
    exact pow_eq_zero_iff three_ne_zero |>.mp (hj.resolve_right hΔ)
  have hValueNeZero_19 : W.c₆ ≠ 0 := by
    intro h6Impl
    have hrel := W.c_relation
    rw [hc₄, h6Impl] at hrel
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hrel
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₆ ≠ 0 := (map_ne_zero σ).mpr hValueNeZero_19
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ UpperHalfPlane.ρ / σ W.c₆ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) modularFormNeZero_4) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 6)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := periodPair_10 UpperHalfPlane.ρ μ hμ0 with hL
  have hper : CorollariesCondition_2 (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, modularFormIdentity, modularFormEqZero_5, WeierstrassCurve.map_c₄, hc₄, map_zero]
      simp
    · rw [hL, modularFormIdentity_2, WeierstrassCurve.map_c₆, hμ, hc]
      have hE := modularFormNeZero_4
      field_simp
  have hmul : ∀ ω ∈ L.lattice, (UpperHalfPlane.ρ : ℂ) * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * UpperHalfPlane.ρ := rfl
    rw [h1, h2]
    push_cast
    linear_combination (-(n : ℂ) * μ) * UpperHalfPlane.ρ_sq
  obtain ⟨k, hk⟩ := h σ L hper _ hmul
  have himImpl : (UpperHalfPlane.ρ : ℂ).im = 0 := by rw [hk]; simp
  exact UpperHalfPlane.ρ.im_pos.ne' himImpl

theorem jInvDistinct {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : PeriodPairLatticeCondition_2 W) : jInv W ≠ 1728 := by
  intro hj
  rw [jInv, div_eq_iff hΔ] at hj
  have hValueNeZero_19 : W.c₆ = 0 := by
    have hrel := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination hj + hrel
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hc₄ : W.c₄ ≠ 0 := by
    intro h4
    rw [h4] at hj
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hj.symm
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₄ ≠ 0 := (map_ne_zero σ).mpr hc₄
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / σ W.c₄ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) modularFormNeZero_2) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := periodPair_10 UpperHalfPlane.I μ hμ0 with hL
  have hper : CorollariesCondition_2 (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, modularFormIdentity, WeierstrassCurve.map_c₄, hμ, hc]
      have hE := modularFormNeZero_2
      field_simp
    · rw [hL, modularFormIdentity_2, modularFormEqZero_3, WeierstrassCurve.map_c₆, hValueNeZero_19, map_zero]
      simp
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨k, hk⟩ := h σ L hper Complex.I hmul
  have himImpl := congrArg Complex.im hk
  simp at himImpl

end Corollaries.LargeModPImage
