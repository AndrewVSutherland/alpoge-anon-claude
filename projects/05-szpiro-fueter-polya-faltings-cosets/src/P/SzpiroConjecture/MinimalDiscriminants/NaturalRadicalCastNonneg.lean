module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma powIdentity_964 {x : ℝ} (hx : 0 ≤ x) (e : ℝ) :
    (x ^ (e / 6)) ^ 6 = x ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

private lemma powIdentity_1149 {A r : ℝ} (ε : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) :
    ((8 * A) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * r ^ (1 + ε)) ^ 6 =
      8 * A * (4 * r) ^ (6 + 6 * ε) := by
  have h8Impl : ((8 * A) ^ (1 / 6 : ℝ)) ^ 6 = 8 * A := by
    rw [powIdentity_964 (by positivity) 1, Real.rpow_one]
  have h4 : ((4 : ℝ) ^ (1 + ε)) ^ 6 = 4 ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, powIdentity_964 (by norm_num)]
  have hPowIdentity_121 : (r ^ (1 + ε)) ^ 6 = r ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, powIdentity_964 hr]
  rw [mul_pow, mul_pow, h8Impl, h4, hPowIdentity_121, Real.mul_rpow (by norm_num) hr]
  ring

theorem naturalRadicalCastNonneg : QualitativeNaturalAbcCondition_7 := by
  intro hCompInProof_15 hLogLeZ ε hε
  obtain ⟨C, hC⟩ := hLogLeZ (6 * ε) (by positivity)
  refine ⟨(8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε), ?_⟩
  intro a b c ha hb hab habc
  obtain ⟨W, hΔ, hminImpl, hc₄, hN⟩ := hCompInProof_15 a b c ha hb hab habc
  have hS := hC W hΔ hminImpl
  have hr : (0 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hc : (c : ℝ) ^ 6 ≤ 8 * |(W.c₄ : ℝ)| ^ 3 := by
    have h2 : (c : ℝ) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast hc₄
    calc (c : ℝ) ^ 6 = ((c : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      _ = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
  have hPowEqBy_480 : |(W.c₄ : ℝ)| ^ 3 ≤ C * (corollariesInProof_3 W : ℝ) ^ (6 + 6 * ε) := by
    refine le_trans ?_ hS
    have hmax : |W.c₄| ^ 3 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast hmax
  have hN' : (corollariesInProof_3 W : ℝ) ≤ 4 * (naturalRadical (a * b * c) : ℝ) := by exact_mod_cast hN
  have hCNImpl : C * (corollariesInProof_3 W : ℝ) ^ (6 + 6 * ε) ≤
      |C| * (4 * (naturalRadical (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
    calc C * (corollariesInProof_3 W : ℝ) ^ (6 + 6 * ε)
        ≤ |C| * (corollariesInProof_3 W : ℝ) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (4 * (naturalRadical (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hN' (by positivity)) (abs_nonneg C)
  have h6Impl : (c : ℝ) ^ 6 ≤
      ((8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)) ^ 6 := by
    rw [powIdentity_1149 ε (abs_nonneg C) hr]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h6Impl

end Corollaries

