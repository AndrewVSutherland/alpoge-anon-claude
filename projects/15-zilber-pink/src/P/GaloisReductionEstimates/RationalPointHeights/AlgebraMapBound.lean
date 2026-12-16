module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep

theorem logLeMul_2 {algebraMapInProof R B B₁ κ : ℝ} (hc : 100 ≤ algebraMapInProof) (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hκ : 0 < κ)
    (hOneStrictBound_3 : κ ≤ 1) :
    algebraMapInProof + algebraMapInProof * (2 * algebraMapInProof * R + 4) * Real.log (2 * (2 * algebraMapInProof * R + 4) / (κ / (10 * (B + B₁ + 3)))) ^ 2 +
        2 * (algebraMapInProof * (4 * algebraMapInProof * R + 10) * Real.log (2 * (4 * algebraMapInProof * R + 10) / (κ / (10 * (B + B₁ + 3))))) +
        2 * (algebraMapInProof * R * Real.log (2 * R / (κ / (10 * (B + B₁ + 3))))) ≤
      100 * algebraMapInProof ^ 3 * R * Real.log (100 * algebraMapInProof * R * (B + B₁ + 3) / κ) ^ 2 := by
  have hc0 : 0 < algebraMapInProof := by linarith
  have hR0Impl : 0 < R := by linarith
  have hcR : 100 ≤ algebraMapInProof * R := by nlinarith
  have hrw : ∀ a : ℝ, 2 * a / (κ / (10 * (B + B₁ + 3))) = 20 * a * (B + B₁ + 3) / κ := by
    intro a
    rw [div_div_eq_mul_div]
    ring
  rw [hrw (2 * algebraMapInProof * R + 4), hrw (4 * algebraMapInProof * R + 10), hrw R]
  set D := B + B₁ + 3 with hD
  have frameInProof_9 : 3 ≤ D := by linarith
  set X := 100 * algebraMapInProof * R * D / κ with hX
  have hbound : ∀ a : ℝ, 1 ≤ a → 20 * a ≤ 100 * algebraMapInProof * R →
      0 ≤ Real.log (20 * a * D / κ) ∧ Real.log (20 * a * D / κ) ≤ Real.log X := by
    intro a ha1Impl ha2Impl
    have h1 : 1 ≤ 20 * a * D / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith
    have h2 : 20 * a * D / κ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hκ.le
      nlinarith
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have varsX : 3 ≤ X := by
    rw [hX, le_div_iff₀ hκ]
    nlinarith
  have hL1Impl : 1 ≤ Real.log X := by
    have he := Real.exp_one_lt_three
    have hle : Real.exp 1 ≤ X := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hle
  obtain ⟨hMinpolyIdentity_19, l1⟩ := hbound (2 * algebraMapInProof * R + 4) (by nlinarith) (by nlinarith)
  obtain ⟨hMinpoly_2, l2Impl⟩ := hbound (4 * algebraMapInProof * R + 10) (by nlinarith) (by nlinarith)
  obtain ⟨hHbound_12, expLeNorm⟩ := hbound R hR (by nlinarith)
  set L := Real.log X
  set a1 := Real.log (20 * (2 * algebraMapInProof * R + 4) * D / κ)
  set a2 := Real.log (20 * (4 * algebraMapInProof * R + 10) * D / κ)
  set a3 := Real.log (20 * R * D / κ)
  have hlength : L ≤ L ^ 2 := by nlinarith
  have s1 : a1 ^ 2 ≤ L ^ 2 := by nlinarith
  have t0 : algebraMapInProof ≤ algebraMapInProof * L ^ 2 := by nlinarith
  have t1 : algebraMapInProof * (2 * algebraMapInProof * R + 4) * a1 ^ 2 ≤ algebraMapInProof * (2 * algebraMapInProof * R + 4) * L ^ 2 :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg hc0.le (by linarith))
  have t2 : algebraMapInProof * (4 * algebraMapInProof * R + 10) * a2 ≤ algebraMapInProof * (4 * algebraMapInProof * R + 10) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0.le (by linarith))
  have t3Impl : algebraMapInProof * R * a3 ≤ algebraMapInProof * R * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcc : 100 * (algebraMapInProof * R) ≤ algebraMapInProof * (algebraMapInProof * R) := mul_le_mul_of_nonneg_right hc (by linarith)
  have univPiFinset : algebraMapInProof * L ^ 2 * (10 * algebraMapInProof * R + 2 * R + 25) ≤ algebraMapInProof * L ^ 2 * (100 * algebraMapInProof ^ 2 * R) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc0.le (sq_nonneg L))
  nlinarith [t0, t1, t2, t3Impl, univPiFinset]

theorem algebraMapBound_8 {algebraMapInProof E κ δ : ℝ} (hc : 100 ≤ algebraMapInProof) (hE : 0 ≤ E) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hMulBound_30 : 30 * δ ≤ κ) :
    2 * (2 * κ + 2 * δ) + ((algebraMapInProof + 1) * E + 3 * δ) + (algebraMapInProof * E + 3 * δ) + 2 * ((algebraMapInProof + 1) * κ + 3 * δ) ≤
      10 * algebraMapInProof * (E + κ) := by
  nlinarith [mul_le_mul_of_nonneg_right hc hE, mul_le_mul_of_nonneg_right hc hκ.le]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
