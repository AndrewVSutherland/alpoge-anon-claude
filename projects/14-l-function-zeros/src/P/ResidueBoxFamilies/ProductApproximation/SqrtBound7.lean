module
public import P.ResidueBoxFamilies.ProductApproximation.PowLeOne

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowZeroLeSqrtTheory

theorem sqrtBound_29 {N L n q z ε o locInProof_64 : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hn : 2 ≤ n) (hnq : n ≤ q) (hz0Impl : 0 ≤ z)
    (hz : z ≤ q) (hε0 : 0 ≤ ε) (hε : ε ≤ 2) (hONonneg_2 : 0 ≤ o) (ho : o ≤ 1) (hLogBound_42 : 1000 ≤ locInProof_64)
    (hnn : 10 ^ 5 * q * locInProof_64 ^ 2 ≤ n ^ 2) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * locInProof_64 +
        100 * Real.sqrt (N * L * z) * locInProof_64 ≤ n * Real.sqrt (N * L) := by
  have hL0Impl : (0 : ℝ) ≤ L := by linarith
  have inlInr : (0 : ℝ) ≤ N := by linarith
  have hn0Impl : (0 : ℝ) < n := by linarith
  have hValueNonneg_49 : (0 : ℝ) ≤ locInProof_64 := by linarith
  have ha1Impl : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hb1 : (1 : ℝ) ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  rw [Real.sqrt_mul hL0Impl (n + 1), Real.sqrt_mul (mul_nonneg inlInr hL0Impl) z, Real.sqrt_mul inlInr L]
  set a := Real.sqrt N
  set b := Real.sqrt L
  set s := Real.sqrt (n + 1)
  set t := Real.sqrt z
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0Impl : 0 ≤ t := Real.sqrt_nonneg _
  have hu0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hs2Impl : s ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have htu : t ≤ Real.sqrt q := Real.sqrt_le_sqrt hz
  have hLeOfLtIdentity_2 : 10 ^ 5 * n * locInProof_64 ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg locInProof_64]
  have hlq : 10 ^ 5 * locInProof_64 ^ 2 ≤ n := by nlinarith
  have hl : locInProof_64 ≤ n / 10 ^ 8 := by nlinarith
  have hu : Real.sqrt q * locInProof_64 ≤ n / 316 := by
    have h1 : (Real.sqrt q * locInProof_64) ^ 2 ≤ (n / 316) ^ 2 := by
      rw [mul_pow, hu2]
      nlinarith
    nlinarith [mul_nonneg hu0 hValueNonneg_49]
  have hs : s * locInProof_64 ≤ n / 200 := by
    have h1 : (s * locInProof_64) ^ 2 ≤ (n / 200) ^ 2 := by
      rw [mul_pow, hs2Impl]
      nlinarith [sq_nonneg locInProof_64]
    nlinarith [mul_nonneg hs0 hValueNonneg_49]
  have ht : t * locInProof_64 ≤ Real.sqrt q * locInProof_64 := mul_le_mul_of_nonneg_right htu hValueNonneg_49
  have inner : 40 * locInProof_64 + 10 * (s * locInProof_64) + 100 * (t * locInProof_64) ≤ n := by linarith
  have hb0Impl : 0 ≤ b := by linarith
  have e1 : ε * b * locInProof_64 ≤ 2 * b * locInProof_64 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hb0Impl) hValueNonneg_49
  have e2 : (o + 1) * locInProof_64 ≤ 2 * b * locInProof_64 :=
    mul_le_mul_of_nonneg_right (by linarith) hValueNonneg_49
  have e3Impl := mul_le_mul_of_nonneg_left inner hb0Impl
  have inner2 : 10 * (ε * b + b * s + o + 1) * locInProof_64 + 100 * (b * t) * locInProof_64 ≤ n * b := by nlinarith
  calc 10 * a * (ε * b + b * s + o + 1) * locInProof_64 + 100 * (a * b * t) * locInProof_64
      = a * (10 * (ε * b + b * s + o + 1) * locInProof_64 + 100 * (b * t) * locInProof_64) := by ring
    _ ≤ a * (n * b) := mul_le_mul_of_nonneg_left inner2 (by linarith)
    _ = n * (a * b) := by ring

end ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowZeroLeSqrtTheory
