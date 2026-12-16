module
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxNeZeroTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem logLeMax {T e : ℝ} {c c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ c)⁻¹)
    (hc : c₁ + 2 ≤ c) : 100 * e * T ≤ (T ^ c₁)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hc' : T ^ c₁ * T ^ 2 ≤ T ^ c := by
    rw [← pow_add]
    exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hpc : 0 < T ^ c := by positivity
  have hpc₁ : 0 < T ^ c₁ := by positivity
  have h1 : 100 * e * T ≤ T ^ 2 * (T ^ c)⁻¹ := by
    have hmarkedImpl : 100 * T ≤ T ^ 2 := by nlinarith
    have hinv : 0 ≤ (T ^ c)⁻¹ := by positivity
    calc 100 * e * T = (100 * T) * e := by ring
      _ ≤ T ^ 2 * (T ^ c)⁻¹ := mul_le_mul hmarkedImpl he he0 (by positivity)
  have h2 : T ^ 2 * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpc, ← div_eq_inv_mul, le_div_iff₀ hpc₁]
    linarith
  linarith

theorem zModLeRangeIoi (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) (X : MixedSampleSpace → ZMod q), IsUniformLocal X →
      radius (J.Y X) ^ 2 ≤ rangeIoi sc.n a a + (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 2, fun c hc w sc g hR q _ a J X hX => ?_⟩
  have h := J.rangeIoiLeMul w hX
  have hkeyImpl := logLeMax sc.tEqLeSelfPowLe sc.valuePos.le hR.1.1 hc
  have h' := (abs_le.mp h).2
  linarith

end ArtinLSeries.BoxNeZeroTheory_2
