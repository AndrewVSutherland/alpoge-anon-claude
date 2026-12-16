module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition3

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries IsDedekindDomain NumberField

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma vAddIdentity_38 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd w (x * y) = vAdd w x + vAdd w y := by
  unfold vAdd
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma vAddIdentity_44 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd w (x / y) = vAdd w x - vAdd w y := by
  unfold vAdd
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma vAddIdentity_17 (x : L) (n : ℕ) : vAdd w (x ^ n) = n * vAdd w x := by
  unfold vAdd
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma vAddEqZero_16 : vAdd w (0 : L) = 0 := by
  unfold vAdd
  rw [map_zero, WithZero.log_zero, neg_zero]

private lemma vAddEqZero_4 {x : L} (hx : w.valuation L x = 1) : vAdd w x = 0 := by
  unfold vAdd
  rw [hx, WithZero.log_one, neg_zero]

private lemma vAddIffValuation_5 {x : L} (hx : x ≠ 0) : 0 < vAdd w x ↔ w.valuation L x < 1 := by
  unfold vAdd
  rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx) one_ne_zero]

private lemma valuationEqOne_179 (h6Impl : w.valuation L 6 = 1) : w.valuation L 1728 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h3 : w.valuation L 3 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, h6Impl]
  have h2' : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    calc 1 = w.valuation L 2 * w.valuation L 3 := h23.symm
      _ ≤ w.valuation L 2 * 1 := by gcongr
      _ = w.valuation L 2 := mul_one _
  have h3Impl : w.valuation L 3 = 1 := by rwa [h2', one_mul] at h23
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2', h3Impl, one_pow, one_pow,
    one_mul]

private lemma vAddIdentity_49 {c₄ c₆ Δ : L} (hdisc : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (hΔ : Δ ≠ 0)
    (hunit : w.valuation L 1728 = 1) (hpos : 0 < vAdd w (c₄ ^ 3 / Δ)) :
    3 * vAdd w c₄ - vAdd w Δ = vAdd w (c₄ ^ 3 / Δ) ∧ 2 * vAdd w c₆ - vAdd w Δ = 0 := by
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  have hc₄ : c₄ ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero, zero_div, vAddEqZero_16] at hpos
    exact lt_irrefl _ hpos
  have hj : c₄ ^ 3 / Δ ≠ 0 := div_ne_zero (pow_ne_zero _ hc₄) hΔ
  have hlt : w.valuation L (c₄ ^ 3 / Δ) < w.valuation L 1728 := hunit ▸ (vAddIffValuation_5 w hj).1 hpos
  have hvalImpl : w.valuation L (c₄ ^ 3 / Δ - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, hunit]
  have hValueNeZero_19 : c₆ ≠ 0 := by
    rintro rfl
    rw [hsub, zero_pow two_ne_zero, zero_div, map_zero] at hvalImpl
    exact zero_ne_one hvalImpl
  have hb := vAddEqZero_4 w hvalImpl
  rw [hsub, vAddIdentity_44 w (pow_ne_zero _ hValueNeZero_19) hΔ, vAddIdentity_17] at hb
  rw [vAddIdentity_44 w (pow_ne_zero _ hc₄) hΔ, vAddIdentity_17]
  push_cast at hb ⊢
  constructor <;> linarith

theorem hdiscHunit : EtaleCoordinatesPrimesCondition_7 := by
  intro L _ _ w c₄ c₆ Δ y k hdisc hΔ hy h6Impl hj hk hN
  have hunit := valuationEqOne_179 w h6Impl
  have hN' : vAdd w (y ^ 24 / Δ ^ (2 * k)) = 24 * vAdd w y - (2 * k : ℕ) * vAdd w Δ := by
    rw [vAddIdentity_44 w (pow_ne_zero _ hy) (pow_ne_zero _ hΔ), vAddIdentity_17, vAddIdentity_17]
    push_cast
    ring
  rw [hN'] at hN ⊢
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  unfold arithmeticVariants_15
  split_ifs with hB hA₁ hA₂
  · have hValueNeZero_19 : c₆ ≠ 0 := by
      rintro rfl
      rw [hsub, zero_pow two_ne_zero, zero_div, vAddEqZero_16] at hB
      exact zero_ne_one hB
    have hc₄ : c₄ ≠ 0 := by
      rintro rfl
      rw [zero_pow three_ne_zero, zero_div, zero_sub] at hB
      unfold vAdd at hB
      rw [Valuation.map_neg, hunit, WithZero.log_one, neg_zero] at hB
      exact zero_ne_one hB
    have iooCarrier_5 : vAdd w (c₄ ^ 3 / Δ) = 0 := by
      by_contra hNeInProof
      have h₁ := (vAddIffValuation_5 w (div_ne_zero (pow_ne_zero _ hc₄) hΔ)).1
        (lt_of_le_of_ne hj (Ne.symm hNeInProof))
      have hs : c₄ ^ 3 / Δ - 1728 ≠ 0 := by
        rw [hsub]
        exact div_ne_zero (pow_ne_zero _ hValueNeZero_19) hΔ
      have h₂ := (vAddIffValuation_5 w hs).1 (by rw [hB]; exact one_pos)
      have hle := Valuation.map_sub (w.valuation L) (c₄ ^ 3 / Δ) (c₄ ^ 3 / Δ - 1728)
      rw [sub_sub_cancel, hunit] at hle
      exact absurd hle (not_le.2 (max_lt h₁ h₂))
    rw [hsub, vAddIdentity_44 w (pow_ne_zero _ hValueNeZero_19) hΔ, vAddIdentity_17] at hB
    rw [vAddIdentity_44 w (pow_ne_zero _ hc₄) hΔ, vAddIdentity_17] at iooCarrier_5
    push_cast at hB iooCarrier_5
    rcases hk with rfl | ⟨rfl, -⟩ <;> · push_cast at hN ⊢; omega
  · obtain ⟨rfl, hA⟩ := hA₁
    obtain ⟨ha, hb⟩ := vAddIdentity_49 w hdisc hΔ hunit (by rw [hA]; exact one_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · obtain ⟨rfl, hA⟩ := hA₂
    obtain ⟨ha, hb⟩ := vAddIdentity_49 w hdisc hΔ hunit (by rw [hA]; exact two_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · exact_mod_cast hN

end Arithmetic.Variants.ModularFormHeights
