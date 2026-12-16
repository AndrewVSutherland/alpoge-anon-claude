module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CorollariesLogCotangentCondition2
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SMembership

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module Arithmetic.V.EffectiveForm

theorem hdataValuationCondition_2 : CorollariesLogCotangentCondition_30 := by
  intro Γ Γ' hJImpl hL g k _ _ θ r ι ι' _ ρ hρ ω G hspImpl hclImpl hΛ hdata hframesInProof K _ _ o ζ hgen σ hσ heightLeFinrank F E _ _ _ _ _ _ _ _
  have hΓ : ValuationCondition Γ := hJImpl.1
  have hr : r + 1 ≤ g := hdata.2.2.2.1
  set d := finrank ℚ F with hSubEqD
  set MvPolynomialIsHomogeneousCondition_2 := (discr F).natAbs with discrNatAbs_8
  have hd : d ≤ MvPolynomialIsHomogeneousCondition_2 := finrankLeDiscr F
  have hDn : 1 ≤ MvPolynomialIsHomogeneousCondition_2 := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := sMembership_14 hΓ G σ (a := Γ (g + d))
    (hr.trans ((Nat.le_add_right g d).trans (hΓ.bLePow 1 (g + d)))) F E
    (Γ (g + d) * d) (3 ^ 0 * (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun P n z subringInProof_502 hn hnPImpl => ?_⟩
  · set b := g + MvPolynomialIsHomogeneousCondition_2
    have h1 : Γ (g + d) ≤ Γ^[1] b := hΓ.powBoundInProof_4 (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have h10Impl : Γ^[9] (Γ (g + d)) ≤ Γ^[10] b := hΓ.powBoundInProof_32 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.powBoundInProof_7 b)
    have hD : Γ (g + d) * d ≤ Γ^[2] b :=
      hΓ.mulLeMax h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have h3D : 3 * MvPolynomialIsHomogeneousCondition_2 ≤ Γ^[3] b := hΓ.mulLeMax h3 (hΓ.up (show MvPolynomialIsHomogeneousCondition_2 ≤ Γ^[0] b by show MvPolynomialIsHomogeneousCondition_2 ≤ b; omega) (by norm_num))
    have hp2 : (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.derivIdealSheafIterate_pow_le h3D (hΓ.up h1 (by norm_num))
    have hB : 3 ^ 0 * (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d) ≤ Γ^[4] b := by rw [pow_zero, one_mul]; exact hp2
    have hbal : Γ (g + d) * d + 3 ^ 0 * (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d) ≤ Γ^[5] b :=
      hΓ.add_memInProof (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.powBoundInProof_32 9 hbal
    have hpowImpl : Γ^[9] (Γ (g + d) * d + 3 ^ 0 * (3 * MvPolynomialIsHomogeneousCondition_2) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[15] b :=
      hΓ.derivIdealSheafIterate_pow_le hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (hJImpl.lift (i := 0)).le (hΓ.mulLeMax (hΓ.up h10Impl (by norm_num)) hpowImpl) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, hMap_298, hdegImpl, hFinrankIdentity⟩ :=
      hL g k θ r ι ι' ρ hρ ω G hspImpl hclImpl hΛ hdata hframesInProof K o ζ hgen σ hσ heightLeFinrank F E P n z subringInProof_502 hn hnPImpl
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ hMap_298 ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ hdegImpl
    · refine heightLePow y hDn (x := 0) (by simp) ?_
      have h2 : |(discr F : ℝ)| = (MvPolynomialIsHomogeneousCondition_2 : ℝ) := by
        rw [discrNatAbs_8, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      simpa [h2] using hFinrankIdentity

end Corollaries.LogCotangent
