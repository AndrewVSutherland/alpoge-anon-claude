module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve

private theorem valuationLeOne_7 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)

private theorem integralAtBaseChange (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ) :
    IntegralAt v (W.baseChange ℚ) := by
  simp only [IntegralAt, DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  exact ⟨valuationLeOne_7 v _, valuationLeOne_7 v _,
    valuationLeOne_7 v _, valuationLeOne_7 v _, valuationLeOne_7 v _⟩

private theorem valuationIdentity_175 (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ}
    (h : IsCoprime a b) : v.valuation ℚ (a : ℚ) = 1 ∨ v.valuation ℚ (b : ℚ) = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  have hq : (x : ℚ) * a + y * b = 1 := by exact_mod_cast hxy
  by_contra hNeInProof
  rw [not_or] at hNeInProof
  have ha := lt_of_le_of_ne (valuationLeOne_7 v a) hNeInProof.1
  have hb := lt_of_le_of_ne (valuationLeOne_7 v b) hNeInProof.2
  have hlt : v.valuation ℚ ((x : ℚ) * a + y * b) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' (valuationLeOne_7 v x)).trans_lt ha
    · exact (mul_le_of_le_one_left' (valuationLeOne_7 v y)).trans_lt hb
  rw [hq, map_one] at hlt
  exact lt_irrefl _ hlt

theorem hunitBaseChange : CorollariesCondition_321 := by
  intro hunit W hΔ hcop
  have hValueNeZero_15 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have hexpImpl (v : HeightOneSpectrum (𝓞 ℚ)) : condExp v (W.baseChange ℚ) ≠ 2 := by
    have := hunit ℚ v _ hValueNeZero_15 (integralAtBaseChange v W) (by
      simpa [baseChange, map_Δ, map_c₄] using valuationIdentity_175 v hcop)
    omega
  simp [heightOneSpectrumCondExp, hexpImpl]

end Corollaries.WeierstrassCurveBaseChangeTheory
