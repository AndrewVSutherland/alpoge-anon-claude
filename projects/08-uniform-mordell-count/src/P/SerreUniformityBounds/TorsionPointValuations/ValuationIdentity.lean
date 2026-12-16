module
public import P.SerreUniformityBounds.TorsionPointValuations.BaseChangeToAffine

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace XRepWeierstrassCurveTheory

section Cases

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

omit [Algebra F L] in
private lemma valuationStrictBound_36 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1)
    (h : w.valuation L (a * b) < 1) : w.valuation L a < 1 ∨ w.valuation L b < 1 := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have e1 := le_antisymm ha hc.1
  have e2 := le_antisymm hb hc.2
  rw [map_mul, e1, e2, one_mul] at h
  exact lt_irrefl _ h

omit [Algebra F L] in
private lemma valuationStrictBound_3 {a b c r s : L} (h1 : w.valuation L (c - r * a) < w.valuation L b)
    (h2 : w.valuation L (r - s) < 1) (ha : w.valuation L a ≤ w.valuation L b)
    (hb : w.valuation L b ≠ 0) : w.valuation L (c - s * a) < w.valuation L b := by
  have e : c - s * a = (c - r * a) + (r - s) * a := by ring
  rw [e]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul]
  calc w.valuation L (r - s) * w.valuation L a
        ≤ w.valuation L (r - s) * w.valuation L b := mul_le_mul' le_rfl ha
    _ < 1 * w.valuation L b := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hb)
    _ = w.valuation L b := one_mul _

private lemma valuationLtOne_105 {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ) {z r : L}
    (hz : w.valuation L z ≤ 1) (hr : σ z = r * z) : w.valuation L (z * (r - 1)) < 1 := by
  have := hσ z hz
  rwa [hr, show r * z - z = z * (r - 1) by ring] at this

omit [Algebra F L] in
private lemma valuationLtOne_121 {u a : L} (hu : w.valuation L u = 1)
    (h : w.valuation L (u * a) < 1) : w.valuation L a < 1 := by
  rwa [map_mul, hu, one_mul] at h

omit [Algebra F L] in
private lemma valuationBound_137 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1) :
    w.valuation L (a - b) ≤ 1 ∧ w.valuation L (a + b) ≤ 1 :=
  ⟨le_trans (Valuation.map_sub _ _ _) (max_le ha hb),
    le_trans (Valuation.map_add _ _ _) (max_le ha hb)⟩

private lemma valuationBaseChange (hI : NumberFieldWeierstrassCurveCondition_20) (hJImpl : NumberFieldWeierstrassCurveCondition_21)
    (hG : SubmoduleNumberFieldCondition w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (hValueNeZero_45 : P₀ ≠ 0)
    (hValuationIdentity_3 : w.valuation L (toAffinePoint_28 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (hSLeStep : (baseChangeToAffine_5 W σ S).xRep ≠ S.xRep)
    (h1 : w.valuation L (toAffinePoint_28 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_28 _ P₀ - 1) < 1)
    (hχ : w.valuation L (toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_30 _ P₀ - 1) < 1 ∨
      w.valuation L (toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_30 _ P₀ + 1) < 1) : False := by
  have hValueNonneg_26 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hS0 : S ≠ 0 := by rintro rfl; exact hSLeStep (by rw [map_zero])
  have hBaseChange_3 : baseChangeToAffine_5 W σ S ≠ 0 := valueNeZero_176 W σ hS0
  have ballInProof_13 : p • baseChangeToAffine_5 W σ S = 0 := by rw [← map_nsmul, hS, map_zero]
  have hValuationIdentity_5 := valuationIdentity_64 hI hJImpl hG P₀ hP₀ hValueNeZero_45
  have hValueNeZero_17 : w.valuation L (toAffinePoint_28 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hValuationIdentity_3; exact hValueNonneg_26 hValuationIdentity_3.symm
  have hValueNonneg_21 : w.valuation L (toAffinePoint_30 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hValuationIdentity_5; exact hValueNonneg_26 hValuationIdentity_5.symm
  have hAStrictBound_2 : w.valuation L (toAffinePoint_28 _ S) ≤ w.valuation L (toAffinePoint_28 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le
      (by rw [hValuationIdentity_3]; exact (valuationBound_55 hI hG S hS).1)
  have hLeadingCoeffEqHcoef : w.valuation L (toAffinePoint_30 _ S) ≤ w.valuation L (toAffinePoint_30 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le
      (by rw [hValuationIdentity_5]; exact (valuationBound_55 hI hG S hS).2)
  have hX := valuationStrictBound_3 (valuationStrictBound_9 hI hG hσ P₀ hValuationIdentity_3 S hS) h1 hAStrictBound_2 hValueNeZero_17
  rw [one_mul] at hX
  have hPowEqPowMul : w.valuation L (toAffinePoint_28 _ (baseChangeToAffine_5 W σ S) - toAffinePoint_28 _ S) ^ 6 <
      w.valuation L (W.baseChange L).Δ := by
    rw [← hValuationIdentity_3]; exact pow_lt_pow_left₀ hX zero_le (by norm_num)
  rcases hχ with hc | hc
  · have hY := valuationStrictBound_3 (valuationStrictBound_11 hI hJImpl hG hσ P₀ hP₀ hValueNeZero_45 S hS) hc hLeadingCoeffEqHcoef hValueNonneg_21
    rw [one_mul] at hY
    have hPowStrictBound_3 : w.valuation L (toAffinePoint_30 _ (baseChangeToAffine_5 W σ S) - toAffinePoint_30 _ S) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← hValuationIdentity_5]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    exact hSLeStep (by rw [pEqQ_10 hJImpl hG _ _ ballInProof_13 hS hBaseChange_3 hS0 hPowEqPowMul hPowStrictBound_3])
  · have hY := valuationStrictBound_3 (s := -1) (valuationStrictBound_11 hI hJImpl hG hσ P₀ hP₀ hValueNeZero_45 S hS)
      (by rwa [sub_neg_eq_add]) hLeadingCoeffEqHcoef hValueNonneg_21
    have e : toAffinePoint_30 _ (baseChangeToAffine_5 W σ S) - (-1) * toAffinePoint_30 _ S =
        toAffinePoint_30 _ (baseChangeToAffine_5 W σ S) - toAffinePoint_30 _ (-S) := by
      rw [(toAffineNegYEq _ S).2]; ring
    rw [e] at hY
    have hPowStrictBound_3 : w.valuation L (toAffinePoint_30 _ (baseChangeToAffine_5 W σ S) - toAffinePoint_30 _ (-S)) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← hValuationIdentity_5]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    have hPowEqPowLePowRight_99 : w.valuation L (toAffinePoint_28 _ (baseChangeToAffine_5 W σ S) - toAffinePoint_28 _ (-S)) ^ 6 <
        w.valuation L (W.baseChange L).Δ := by rw [(toAffineNegYEq _ S).1]; exact hPowEqPowMul
    have := pEqQ_10 hJImpl hG _ _ ballInProof_13 (by rw [smul_neg, hS, neg_zero]) hBaseChange_3
      (neg_ne_zero.2 hS0) hPowEqPowLePowRight_99 hPowStrictBound_3
    exact hSLeStep (by rw [this, Affine.Point.xRep_neg])

end Cases

section baseChangeInProof_10

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

private lemma valuationIdentity_124 (hG : SubmoduleNumberFieldCondition w (W.baseChange L) p) {σ : L ≃ₐ[F] L}
    (hσ : ValuationCondition_9 w σ) {mvPolynomialInProof_1018 η α χ : L} (hValueNeZero_17 : mvPolynomialInProof_1018 ≠ 0) (hValueNonneg_21 : η ≠ 0)
    (hValuationIdentity_3 : w.valuation L mvPolynomialInProof_1018 ^ 6 = w.valuation L (W.baseChange L).Δ)
    (hValuationIdentity_5 : w.valuation L η ^ 4 = w.valuation L (W.baseChange L).Δ)
    (aevalInProof_87 : σ mvPolynomialInProof_1018 = α * mvPolynomialInProof_1018) (hMulIdentity_22 : σ η = χ * η)
    (hpmImpl : w.valuation L (α - 1) < 1 →
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) → False)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (α + 1) < 1 ∧ w.valuation L (χ ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ w.valuation L (α - θ) < 1 ∧
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv (W.baseChange L)) < 1) := by
  obtain ⟨-, -, -, hc4Impl, hc6Impl, -⟩ := baseChangeIdentity_3 W σ
  set E := W.baseChange L with hE
  have hΔ := hG.hΔ
  have hValueNonneg_26 : w.valuation L E.Δ ≠ 0 := by simpa using hΔ
  have hValuationDistinct_54 : w.valuation L mvPolynomialInProof_1018 ≠ 0 := by simpa using hValueNeZero_17
  have hValuationDistinct_36 : w.valuation L η ≠ 0 := by simpa using hValueNonneg_21
  obtain ⟨h2, h3, -⟩ := valuationIdentity_44 w p hG.h6Impl
  have hValuationIdentity_85 : w.valuation L (σ mvPolynomialInProof_1018) = w.valuation L mvPolynomialInProof_1018 :=
    (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1
      (by rw [hValuationIdentity_3]; exact valuationIdentity_80 W hσ hΔ hValuationIdentity_3)
  have hValuationIdentity_124 : w.valuation L (σ η) = w.valuation L η :=
    (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1
      (by rw [hValuationIdentity_5]; exact valuationIdentity_80 W hσ hΔ hValuationIdentity_5)
  have hElimEqWithZero : w.valuation L α = 1 := by
    rw [aevalInProof_87, map_mul] at hValuationIdentity_85
    calc w.valuation L α = w.valuation L α * w.valuation L mvPolynomialInProof_1018 / w.valuation L mvPolynomialInProof_1018 := by
          rw [mul_div_assoc, div_self hValuationDistinct_54, mul_one]
      _ = 1 := by rw [hValuationIdentity_85, div_self hValuationDistinct_54]
  have hAlgebraMapIdentity_77 : w.valuation L χ = 1 := by
    rw [hMulIdentity_22, map_mul] at hValuationIdentity_124
    calc w.valuation L χ = w.valuation L χ * w.valuation L η / w.valuation L η := by
          rw [mul_div_assoc, div_self hValuationDistinct_36, mul_one]
      _ = 1 := by rw [hValuationIdentity_124, div_self hValuationDistinct_36]
  have hValueEqZero_20 : χ ≠ 0 := by intro h; rw [h, map_zero] at hAlgebraMapIdentity_77; exact zero_ne_one hAlgebraMapIdentity_77
  have hValuationEqMapPow_2 : w.valuation L (χ ^ 2) = 1 := by rw [map_pow, hAlgebraMapIdentity_77, one_pow]
  have hValuationIdentity_17 : w.valuation L (1728 : L) = 1 := by
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have algebraMapInProof_153 : w.valuation L (mvPolynomialInProof_1018 ^ 3 / η ^ 2) = 1 := by
    have : w.valuation L mvPolynomialInProof_1018 ^ 3 = w.valuation L η ^ 2 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1
        (by rw [← pow_mul, ← pow_mul]; norm_num; rw [hValuationIdentity_3, hValuationIdentity_5])
    rw [map_div₀, map_pow, map_pow, this, div_self (pow_ne_zero _ hValuationDistinct_36)]
  have hrel : E.c₄ ^ 3 / E.Δ - E.c₆ ^ 2 / E.Δ = 1728 := by
    rw [div_sub_div_same, ← E.c_relation, mul_div_assoc, div_self hΔ, mul_one]
  have hSubmoduleIdentity_5 : w.valuation L (E.c₄ ^ 3 / E.Δ) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hG.hc zero_le
  have hValueEqZero_23 : w.valuation L (E.c₆ ^ 2 / E.Δ) ≤ 1 := by
    have e : E.c₆ ^ 2 / E.Δ = E.c₄ ^ 3 / E.Δ - 1728 := by rw [← hrel]; ring
    rw [e]; exact (valuationBound_137 hSubmoduleIdentity_5 hValuationIdentity_17.le).1
  have hunit : w.valuation L (E.Δ / η ^ 4) = 1 := by
    rw [map_div₀, map_pow, hValuationIdentity_5, div_self hValueNonneg_26]
  have hCc : w.valuation L (E.c₄ * mvPolynomialInProof_1018 / η ^ 2) ^ 3 = w.valuation L (E.c₄ ^ 3 / E.Δ) := by
    rw [← map_pow, show (E.c₄ * mvPolynomialInProof_1018 / η ^ 2) ^ 3 =
        E.c₄ ^ 3 / E.Δ * (E.Δ / η ^ 4) * (mvPolynomialInProof_1018 ^ 3 / η ^ 2) by field_simp,
      map_mul, map_mul, algebraMapInProof_153, hunit, mul_one, mul_one]
  have hDrestrict : w.valuation L (E.c₆ / η ^ 2) ^ 2 = w.valuation L (E.c₆ ^ 2 / E.Δ) := by
    rw [← map_pow, show (E.c₆ / η ^ 2) ^ 2 = E.c₆ ^ 2 / E.Δ * (E.Δ / η ^ 4) by field_simp,
      map_mul, hunit, mul_one]
  have hValuationIdentity_131 : w.valuation L (E.c₄ * mvPolynomialInProof_1018 / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le (by rw [hCc, one_pow]; exact hSubmoduleIdentity_5)
  have hValuationIdentity_74 : w.valuation L (E.c₆ / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [hDrestrict, one_pow]; exact hValueEqZero_23)
  have ha3Impl : w.valuation L (α ^ 3 - χ ^ 2) < 1 := by
    have hr : σ (mvPolynomialInProof_1018 ^ 3 / η ^ 2) = α ^ 3 / χ ^ 2 * (mvPolynomialInProof_1018 ^ 3 / η ^ 2) := by
      rw [map_div₀, map_pow, map_pow, aevalInProof_87, hMulIdentity_22]; field_simp
    have := valuationLtOne_121 algebraMapInProof_153 (valuationLtOne_105 hσ algebraMapInProof_153.le hr)
    rw [show α ^ 3 - χ ^ 2 = χ ^ 2 * (α ^ 3 / χ ^ 2 - 1) by field_simp, map_mul, hValuationEqMapPow_2, one_mul]
    exact this
  have hb : w.valuation L (E.c₆ / η ^ 2 * (1 - χ ^ 2)) < 1 := by
    have hr : σ (E.c₆ / η ^ 2) = 1 / χ ^ 2 * (E.c₆ / η ^ 2) := by
      rw [map_div₀, map_pow, hMulIdentity_22, hc6Impl]; field_simp
    have := valuationLtOne_105 hσ hValuationIdentity_74 hr
    rw [show E.c₆ / η ^ 2 * (1 - χ ^ 2) = χ ^ 2 * (E.c₆ / η ^ 2 * (1 / χ ^ 2 - 1)) by
      field_simp, map_mul, hValuationEqMapPow_2, one_mul]
    exact this
  have hc : w.valuation L (E.c₄ * mvPolynomialInProof_1018 / η ^ 2 * (α - χ ^ 2)) < 1 := by
    have hr : σ (E.c₄ * mvPolynomialInProof_1018 / η ^ 2) = α / χ ^ 2 * (E.c₄ * mvPolynomialInProof_1018 / η ^ 2) := by
      rw [map_div₀, map_mul, map_pow, aevalInProof_87, hMulIdentity_22, hc4Impl]; field_simp
    have := valuationLtOne_105 hσ hValuationIdentity_131 hr
    rw [show E.c₄ * mvPolynomialInProof_1018 / η ^ 2 * (α - χ ^ 2) =
        χ ^ 2 * (E.c₄ * mvPolynomialInProof_1018 / η ^ 2 * (α / χ ^ 2 - 1)) by field_simp, map_mul, hValuationEqMapPow_2, one_mul]
    exact this
  have hValuationBoundIdentity_12 := valuationBound_137 hElimEqWithZero.le (le_of_eq (map_one _))
  have hValuationBoundIdentity_15 := valuationBound_137 hAlgebraMapIdentity_77.le (le_of_eq (map_one _))
  have hJInvEqPow : jInv E = E.c₄ ^ 3 / E.Δ := rfl
  rcases lt_or_eq_of_le hValueEqZero_23 with hK | hK
  · have hJ1 : w.valuation L (E.c₄ ^ 3 / E.Δ) = 1 := by
      refine le_antisymm hSubmoduleIdentity_5 (not_lt.1 fun hJImpl => ?_)
      have := Valuation.map_sub_lt _ hJImpl hK
      rw [hrel, hValuationIdentity_17] at this
      exact lt_irrefl _ this
    have hValuationIdentity_51 : w.valuation L (E.c₄ * mvPolynomialInProof_1018 / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [hCc, hJ1, one_pow])
    have hc' := valuationLtOne_121 hValuationIdentity_51 hc
    have famCondition_2 : w.valuation L (α * ((α - 1) * (α + 1))) < 1 := by
      rw [show α * ((α - 1) * (α + 1)) = (α ^ 3 - χ ^ 2) - (α - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ ha3Impl hc'
    have hMulMemAdjoin : w.valuation L (χ ^ 2 - α) < 1 := by rwa [Valuation.map_sub_swap]
    rcases valuationStrictBound_36 hValuationBoundIdentity_12.1 hValuationBoundIdentity_12.2 (valuationLtOne_121 hElimEqWithZero famCondition_2) with hm | hp1
    · exfalso
      refine hpmImpl hm (valuationStrictBound_36 hValuationBoundIdentity_15.1 hValuationBoundIdentity_15.2 ?_)
      rw [show (χ - 1) * (χ + 1) = (χ ^ 2 - α) + (α - 1) by ring]
      exact Valuation.map_add_lt _ hMulMemAdjoin hm
    · left
      refine ⟨hp1, ?_, ?_, ?_⟩
      · rw [show χ ^ 2 + 1 = (χ ^ 2 - α) + (α + 1) by ring]
        exact Valuation.map_add_lt _ hMulMemAdjoin hp1
      · rw [map_div₀, map_pow, div_eq_one_iff_eq hValueNonneg_26] at hJ1; exact hJ1
      · rw [hJInvEqPow, show E.c₄ ^ 3 / E.Δ - 1728 = E.c₆ ^ 2 / E.Δ by rw [← hrel]; ring]
        exact hK
  · have hValuationIdentity_97 : w.valuation L (E.c₆ / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1 (by rw [hDrestrict, hK, one_pow])
    have hb' := valuationLtOne_121 hValuationIdentity_97 hb
    have hValuationEqBy_54 : w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1 := by
      refine valuationStrictBound_36 hValuationBoundIdentity_15.1 hValuationBoundIdentity_15.2 ?_
      rw [show (χ - 1) * (χ + 1) = -(1 - χ ^ 2) by ring, Valuation.map_neg]
      exact hb'
    have hα1 : ¬ w.valuation L (α - 1) < 1 := fun h => hpmImpl h hValuationEqBy_54
    have hValuationEqBy_59 : w.valuation L (E.c₄ ^ 3 / E.Δ) < 1 := by
      refine lt_of_le_of_ne hSubmoduleIdentity_5 fun hJ1 => hα1 ?_
      have hValuationIdentity_51 : w.valuation L (E.c₄ * mvPolynomialInProof_1018 / η ^ 2) = 1 :=
        (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [hCc, hJ1, one_pow])
      have hc' := valuationLtOne_121 hValuationIdentity_51 hc
      rw [show α - 1 = (α - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ hc' hb'
    have hValuationEqLeAntisymm : w.valuation L (α - 1) = 1 := le_antisymm hValuationBoundIdentity_12.1 (not_lt.1 hα1)
    have h31 : w.valuation L ((α - 1) * (α ^ 2 + α + 1)) < 1 := by
      rw [show (α - 1) * (α ^ 2 + α + 1) = (α ^ 3 - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ ha3Impl hb'
    have hq := valuationLtOne_121 hValuationEqLeAntisymm h31
    set θ₁ := ξ ^ 4 with hθ₁
    have hPowEqPowMul_2 : θ₁ ^ 3 = 1 := by rw [hθ₁, ← pow_mul]; exact hξ.pow_eq_one
    have hNNRealDistinct : θ₁ ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hθ : θ₁ ^ 2 + θ₁ + 1 = 0 := by
      have : (θ₁ - 1) * (θ₁ ^ 2 + θ₁ + 1) = 0 := by rw [← sub_eq_zero.2 hPowEqPowMul_2]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hNNRealDistinct)
    have hAlgebraMapIdentity_60 : w.valuation L θ₁ = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1
        (by rw [← map_pow, hPowEqPowMul_2, map_one, one_pow])
    have hValuationEqMapPow : w.valuation L (θ₁ ^ 2) = 1 := by rw [map_pow, hAlgebraMapIdentity_60, one_pow]
    have hf : w.valuation L ((α - θ₁) * (α - θ₁ ^ 2)) < 1 := by
      rw [show (α - θ₁) * (α - θ₁ ^ 2) = α ^ 2 + α + 1 + (θ₁ - 1 - α) * (θ₁ ^ 2 + θ₁ + 1) by
        ring, hθ, mul_zero, add_zero]
      exact hq
    have hJ' : w.valuation L (jInv E) < 1 := by rw [hJInvEqPow]; exact hValuationEqBy_59
    have hK' : w.valuation L E.c₆ ^ 2 = w.valuation L E.Δ := by
      rw [map_div₀, map_pow, div_eq_one_iff_eq hValueNonneg_26] at hK; exact hK
    right
    rcases valuationStrictBound_36 (valuationBound_137 hElimEqWithZero.le hAlgebraMapIdentity_60.le).1 (valuationBound_137 hElimEqWithZero.le hValuationEqMapPow.le).1 hf with
      h | h
    · exact ⟨θ₁, hθ, h, hValuationEqBy_54, hK', hJ'⟩
    · exact ⟨θ₁ ^ 2, by linear_combination (θ₁ ^ 2 - θ₁ + 1) * hθ, h, hValuationEqBy_54, hK', hJ'⟩

lemma valuationIdentity_112 (hI : NumberFieldWeierstrassCurveCondition_20) (hJImpl : NumberFieldWeierstrassCurveCondition_21)
    (hG : SubmoduleNumberFieldCondition w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : ValuationCondition_9 w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (hValueNeZero_45 : P₀ ≠ 0)
    (hValuationIdentity_3 : w.valuation L (toAffinePoint_28 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (hSLeStep : (baseChangeToAffine_5 W σ S).xRep ≠ S.xRep)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (toAffinePoint_28 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_28 _ P₀ + 1) < 1 ∧
      w.valuation L ((toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_30 _ P₀) ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧
      w.valuation L (toAffinePoint_28 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_28 _ P₀ - θ) < 1 ∧
      (w.valuation L (toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_30 _ P₀ - 1) < 1 ∨
        w.valuation L (toAffinePoint_30 _ (baseChangeToAffine_5 W σ P₀) / toAffinePoint_30 _ P₀ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv (W.baseChange L)) < 1) := by
  have hValueNonneg_26 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hValuationIdentity_5 := valuationIdentity_64 hI hJImpl hG P₀ hP₀ hValueNeZero_45
  have hValueNeZero_17 : toAffinePoint_28 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hValuationIdentity_3; exact hValueNonneg_26 hValuationIdentity_3.symm
  have hValueNonneg_21 : toAffinePoint_30 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hValuationIdentity_5; exact hValueNonneg_26 hValuationIdentity_5.symm
  refine valuationIdentity_124 hG hσ hValueNeZero_17 hValueNonneg_21 hValuationIdentity_3 hValuationIdentity_5 ?_ ?_
    (valuationBaseChange hI hJImpl hG hσ P₀ hP₀ hValueNeZero_45 hValuationIdentity_3 S hS hSLeStep) ξ hξ
  · rw [div_mul_cancel₀ _ hValueNeZero_17, (baseChangeMapAddEq_2 W σ P₀).1]
  · rw [div_mul_cancel₀ _ hValueNonneg_21, (baseChangeMapAddEq_2 W σ P₀).2]

end baseChangeInProof_10

end XRepWeierstrassCurveTheory

end Corollaries
