module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

public section

namespace Corollaries

open MeasureTheory

private lemma twoCubicEqPow_2 (W : WeierstrassCurve ℝ) (x : ℝ) :
    twoCubic W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma maxPos_5 (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_cases h4 : W.c₄ = 0
  · have h6Impl : W.c₆ ≠ 0 := by
      intro h6Impl
      apply hΔ
      have h := W.c_relation
      rw [h4, h6Impl] at h
      linarith
    exact lt_max_of_lt_right (by positivity)
  · exact lt_max_of_lt_left (by positivity)

private lemma twoCubicPos_2 (W : WeierstrassCurve ℝ) {s x : ℝ} (hs : 0 < s)
    (h4 : |W.c₄| ≤ s ^ 4) (h6Impl : |W.c₆| ≤ s ^ 6)
    (hx : x ∈ Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12)) :
    0 < twoCubic W x ∧ twoCubic W x ≤ 36 * s ^ 6 := by
  rw [twoCubicEqPow_2]
  set X := x + W.b₂ / 12 with hX
  have hX1 : s ^ 2 ≤ X := by linarith [hx.1]
  have hX2 : X ≤ 2 * s ^ 2 := by linarith [hx.2]
  have hs2Impl : 0 < s ^ 2 := by positivity
  have hClosedBallMembership : 0 < X := lt_of_lt_of_le hs2Impl hX1
  have hc4Impl : |W.c₄ * X| ≤ s ^ 4 * (2 * s ^ 2) := by
    rw [abs_mul, abs_of_pos hClosedBallMembership]
    exact mul_le_mul h4 hX2 hClosedBallMembership.le (by positivity)
  have hBaseChangeEqAlgebraMap_2 := abs_le.1 hc4Impl
  have hBaseChangeEqAlgebraMap_3 := abs_le.1 h6Impl
  have hPowEqPowLePowLeft_8 : (s ^ 2) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hs2Impl.le hX1 3
  have hPowEqPowLePowLeft_6 : X ^ 3 ≤ (2 * s ^ 2) ^ 3 := pow_le_pow_left₀ hClosedBallMembership.le hX2 3
  have hSumUnivSixIdentity : 0 < s ^ 6 := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem maxMaxPos : CorollariesCondition_70 := by
  intro hInt W hΔ
  set M := max (|W.c₄| ^ 3) (W.c₆ ^ 2) with hM
  have hMPos : 0 < M := maxPos_5 W hΔ
  set s := M ^ (1 / 12 : ℝ) with hsdef
  have hs : 0 < s := Real.rpow_pos_of_pos hMPos _
  have hUnionIdentity : s ^ 12 = M := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hMPos.le]
    norm_num
  have hneg : M ^ (-(1 / 12 : ℝ)) = s⁻¹ := Real.rpow_neg hMPos.le _
  have h4 : |W.c₄| ≤ s ^ 4 := by
    have h : |W.c₄| ^ 3 ≤ (s ^ 4) ^ 3 := by
      rw [← pow_mul, hUnionIdentity]
      exact le_max_left _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  have h6Impl : |W.c₆| ≤ s ^ 6 := by
    have h : |W.c₆| ^ 2 ≤ (s ^ 6) ^ 2 := by
      rw [← pow_mul, hUnionIdentity, sq_abs]
      exact le_max_right _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  set I := Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12) with hI
  have hIS : I ⊆ {x : ℝ | 0 < twoCubic W x} := fun x hx =>
    (twoCubicPos_2 W hs h4 h6Impl hx).1
  have hfI : ∀ x ∈ I, (6 * s ^ 3)⁻¹ ≤ (√(twoCubic W x))⁻¹ := by
    intro x hx
    obtain ⟨hpos, hle⟩ := twoCubicPos_2 W hs h4 h6Impl hx
    apply inv_anti₀ (Real.sqrt_pos.2 hpos)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hvol : volume.real I = s ^ 2 := by
    rw [hI, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have hlowImpl : (6 * s ^ 3)⁻¹ * s ^ 2 ≤ ∫ x in I, (√(twoCubic W x))⁻¹ := by
    rw [← hvol]
    exact setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [hI]) hfI
      ((hInt W hΔ).mono_set hIS)
  have hmono : ∫ x in I, (√(twoCubic W x))⁻¹ ≤
      ∫ x in {x : ℝ | 0 < twoCubic W x}, (√(twoCubic W x))⁻¹ :=
    setIntegral_mono_set (hInt W hΔ)
      (Filter.Eventually.of_forall fun x => inv_nonneg.2 (Real.sqrt_nonneg _))
      (Filter.Eventually.of_forall hIS)
  rw [twoCubicInProof, hneg]
  have hkeyImpl : 1 / 3 * s⁻¹ = 2 * ((6 * s ^ 3)⁻¹ * s ^ 2) := by
    field_simp
    ring
  rw [hkeyImpl]
  linarith

end Corollaries
