module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CorollariesLogCotangentCondition2
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SMembership

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module Arithmetic.V.EffectiveForm

theorem hdataValuationCondition : CorollariesLogCotangentCondition_29 := by
  intro Γ Γ' hJImpl hL g k _ _ θ r ι ι' _ ρ hρ ω G hspImpl hclImpl hdata hframesInProof K _ _ o ζ hgen σ hσ heightLeFinrank F E _ _ _ _ _ _ _ _ N
  have hΓ : ValuationCondition Γ := hJImpl.1
  have hr : r + 1 ≤ g := hdata.2.2.2.1
  set d := finrank ℚ F with hSubEqD
  set MvPolynomialIsHomogeneousCondition_2 := (discr F).natAbs with discrNatAbs_8
  have hd : d ≤ MvPolynomialIsHomogeneousCondition_2 := finrankLeDiscr F
  have hDn : 1 ≤ MvPolynomialIsHomogeneousCondition_2 := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := sMembership_14 hΓ G σ (a := Γ g) (hr.trans (hΓ.bLePow 1 g)) F E
    (Γ g * d) (3 ^ (Γ g * N) * (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun z P hP subringInProof_502 hN => ?_⟩
  · set b := g + N + MvPolynomialIsHomogeneousCondition_2
    have hg : g ≤ Γ^[0] b := by show g ≤ b; omega
    have h1 : Γ g ≤ Γ^[1] b := hΓ.powBoundInProof_4 hg
    have h10Impl : Γ^[9] (Γ g) ≤ Γ^[10] b := hΓ.powBoundInProof_32 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.powBoundInProof_7 b)
    have hD : Γ g * d ≤ Γ^[2] b := hΓ.mulLeMax h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have hCoeffLeN : Γ g * N ≤ Γ^[2] b := hΓ.mulLeMax h1 (hΓ.up (show N ≤ Γ^[0] b by show N ≤ b; omega) (by norm_num))
    have hp1 : 3 ^ (Γ g * N) ≤ Γ^[3] b := hΓ.derivIdealSheafIterate_pow_le h3 hCoeffLeN
    have h3D : 3 * MvPolynomialIsHomogeneousCondition_2 ≤ Γ^[3] b := hΓ.mulLeMax h3 (hΓ.up (show MvPolynomialIsHomogeneousCondition_2 ≤ Γ^[0] b by show MvPolynomialIsHomogeneousCondition_2 ≤ b; omega) (by norm_num))
    have hgd : Γ (g + d) ≤ Γ^[1] b := hΓ.powBoundInProof_4 (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have hp2 : (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.derivIdealSheafIterate_pow_le h3D (hΓ.up hgd (by norm_num))
    have hB : 3 ^ (Γ g * N) * (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d) ≤ Γ^[5] b := hΓ.mulLeMax (hΓ.up hp1 (by norm_num)) hp2
    have hbal : Γ g * d + 3 ^ (Γ g * N) * (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d) ≤ Γ^[6] b :=
      hΓ.add_memInProof (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.powBoundInProof_32 9 hbal
    have hpowImpl : Γ^[9] (Γ g * d + 3 ^ (Γ g * N) * (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[16] b :=
      hΓ.derivIdealSheafIterate_pow_le hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (hJImpl.lift (i := 0)).le (hΓ.mulLeMax (hΓ.up h10Impl (by norm_num)) hpowImpl) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, hMap_298, hdegImpl, hFinrankIdentity⟩ :=
      hL g k θ r ι ι' ρ hρ ω G hspImpl hclImpl hdata hframesInProof K o ζ hgen σ hσ heightLeFinrank F E z P hP subringInProof_502
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ hMap_298 ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ hdegImpl
    · refine heightLePow y hDn (x := Γ g * ω.heightOneSpectrumValuation_2 z) ?_ ?_
      · have : (0 : ℝ) ≤ Γ g := Nat.cast_nonneg _
        push_cast
        exact mul_le_mul_of_nonneg_left hN this
      · have h2 : |(discr F : ℝ)| = (MvPolynomialIsHomogeneousCondition_2 : ℝ) := by
          rw [discrNatAbs_8, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        simpa [atSum, h2] using hFinrankIdentity

end Corollaries.LogCotangent
