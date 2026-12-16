import P.NumberFieldHouses.SlopeTwoReduction.UseExt

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

theorem hpreimageSubSize : ArithmeticFlatCondition_7 := by
  intro hFE hASImpl hpreimageSub F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, hValueNonneg_26, hMulEqHcomapEq, hOrder_18, hOrderBound⟩ := hFE F n hn
  have hSizeIdentity_6 : 40 ≤ c.θ := hOrderBound.trans c.size.1
  have hOneLeExp : 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ c.θ := hOrder_18.trans c.size.1
  obtain ⟨y, hy, htermImpl, spanUniv_33, hFrameIdentity_4, hLeTransIdentity_52, hInfinitePlace_9⟩ := hASImpl F ι κ Φ Ψ n k c Δ hΦ hValueNonneg_26 hOneLeExp hSizeIdentity_6
  have hdivImpl : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) :=
    Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, hU0Impl, hM0Impl, hIdealIdentity_44, hIdealIdentity_13, hM, hFlat_2, hUSubsetIcc, hNormFinrankEqBy, hUnivIdentity_2⟩ :=
    hpreimageSub F ι κ Φ Ψ n k c Δ _ hValueNonneg_26 hFrameIdentity_4 hOneLeExp hdivImpl
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact hFrameIdentity_4 (by simp)
    · exact h0
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hMatrixBound := c.completionIdentity
  refine ⟨⟨Δ, y, U, M, ⟨hValueNonneg_26, hU0Impl, hM0Impl, hFrameIdentity_4⟩, ⟨hMulEqHcomapEq, hIdealIdentity_44, hIdealIdentity_13, fun f => (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨hOrder_18, hSizeIdentity_6, hM, ?_, hLeTransIdentity_52⟩, htermImpl, spanUniv_33, ⟨hFlat_2, ?_⟩, hUnivIdentity_2⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) hk3
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * normFinrank U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd

end Arithmetic.Flat
