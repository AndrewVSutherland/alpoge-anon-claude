module
public import P.GaloisReductionEstimates.ResidueInvariance.SubmonoidEndHaveIPrime
public import P.GaloisReductionEstimates.ResidueInvariance.ELeMatrix
public import P.GaloisReductionEstimates.ResidueInvariance.HyyHy
public import P.GaloisReductionEstimates.ResidueInvariance.SubmonoidEndBound
public import P.GaloisReductionEstimates.ResidueInvariance.IsConstructibleMemAsIdeal
public import P.GaloisReductionEstimates.ResidueInvariance.PolynomialIdentityLeSubmonoidEnd
public import P.GaloisReductionEstimates.ResidueInvariance.PowLeMatrix
public import P.GaloisReductionEstimates.ResidueInvariance.PowLeRes
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.ResidueInvariance.DivisorsImageEqPolynomialIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem hPolynomialIdentitySubring.mulLeSubmonoidEnd_4 {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {Λ : Frobenius K} {ζ ζ' : submonoidEnd Λ M} (n : ℕ) (hn : 0 < n)
    (f : OnePoint K → OnePoint K)
    (hpullImpl : ∀ s z, submonoidEnd.isIntegralToSubring s ((n : ℝ≥0) • z) ζ' = (n : ℝ) * submonoidEnd.isIntegralToSubring (f s) z ζ)
    {s s' : OnePoint K} (hs : f s = s') (z : M.F) (Lv : ℝ≥0) (m o : ℝ)
    (h : ((Lv / n : ℝ≥0) : ℝ) * m - o ≤ submonoidEnd.isIntegralToSubring s' ((Lv / n) • z) ζ) :
    (Lv : ℝ) * m - n * o ≤ submonoidEnd.isIntegralToSubring s (Lv • z) ζ' := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : Lv • z = (n : ℝ≥0) • ((Lv / n) • z) := by rw [smul_smul, mul_div_cancel₀ _ hn']
  rw [hz, hpullImpl, hs]
  have hn0Impl : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * ((Lv / n : ℝ≥0) : ℝ) = Lv := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h3 : (n : ℝ) * (((Lv / n : ℝ≥0) : ℝ) * m - o) = Lv * m - n * o := by
    rw [mul_sub, ← mul_assoc, hc]
  linarith

theorem hPolynomialIdentitySubring.logLePow_7 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) :
    Real.log (1 + h) ≤ T ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hLogIdentity_14 : 1 ≤ T ^ 62 := one_le_pow₀ coefficientNormInProof
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 63 = T * T ^ 62 := by ring
    rw [this]; nlinarith
  have h2 : Real.log (1 + h) ≤ 63 * Real.log T := by
    have e : Real.log (T ^ 63) = 63 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log (by linarith) h1
  have h3 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (show 0 < T by linarith); linarith
  nlinarith

theorem hPolynomialIdentitySubring.aLeC {a Z : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ Z) (hZImpl : 1 ≤ Z) : a ≤ Z := by
  nlinarith

theorem hPolynomialIdentitySubring.valDual {x subringInProof_16 inlInr_2 U0Impl hMinInProof_14 β θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hZ1 : 1 ≤ subringInProof_16) (inlInr : 0 ≤ inlInr_2)
    (hU0Impl : 0 ≤ U0Impl) (hN : inlInr_2 ≤ subringInProof_16) (hU : U0Impl ≤ subringInProof_16) (filterInProof_54 : 0 < β) (hABound_5 : β ≤ hMinInProof_14) (hθ : 0 ≤ θ) :
    x ^ 2 * (inlInr_2 + U0Impl) / 2 + 12 * (hMinInProof_14 * (subringInProof_16 + 1) * x ^ 8 + 20 * subringInProof_16 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * hMinInProof_14) +
        2 * ((subringInProof_16 + 1) * x ^ 8) / x ^ 2 ≤ 10 ^ 6 * subringInProof_16 ^ (10 ^ 6 : ℝ) * (θ + x) ^ ((1 : ℝ) / 8) := by
  have ha0 : 0 < hMinInProof_14 := by linarith
  have hxk : ∀ k : ℕ, k ≠ 0 → x ^ k ≤ x := fun k hk => pow_le_of_le_one hx0.le hx1 hk
  have hPowEqLeTrans_7 : subringInProof_16 ≤ subringInProof_16 ^ 3 := le_self_pow₀ hZ1 (by norm_num)
  have t1 : x ^ 2 * (inlInr_2 + U0Impl) / 2 ≤ subringInProof_16 ^ 3 * x := by
    have h := mul_le_mul (hxk 2 (by norm_num)) (show inlInr_2 + U0Impl ≤ 2 * subringInProof_16 by linarith) (by linarith) hx0.le
    nlinarith
  have t2 : 12 * (hMinInProof_14 * (subringInProof_16 + 1) * x ^ 8 + 20 * subringInProof_16 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * hMinInProof_14) ≤
      12 * (subringInProof_16 + 1) * x ^ 4 + 240 * subringInProof_16 ^ 3 * x ^ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 20 * subringInProof_16 ^ 3 * β * x ^ 20 ≤ 20 * subringInProof_16 ^ 3 * hMinInProof_14 * x ^ 20 := by
      have := mul_le_mul_of_nonneg_left hABound_5 (by positivity : (0 : ℝ) ≤ 20 * subringInProof_16 ^ 3 * x ^ 20)
      linarith
    have e1 : (12 * (subringInProof_16 + 1) * x ^ 4 + 240 * subringInProof_16 ^ 3 * x ^ 16) * ((x ^ 2) ^ 2 * hMinInProof_14) =
        12 * (hMinInProof_14 * (subringInProof_16 + 1) * x ^ 8) + 12 * (20 * subringInProof_16 ^ 3 * hMinInProof_14 * x ^ 20) := by ring
    rw [e1]
    linarith
  have t3Impl : 2 * ((subringInProof_16 + 1) * x ^ 8) / x ^ 2 = 2 * (subringInProof_16 + 1) * x ^ 6 := by
    rw [div_eq_iff (by positivity)]
    ring
  have b1Impl : 12 * (subringInProof_16 + 1) * x ^ 4 ≤ 24 * subringInProof_16 ^ 3 * x := by
    have := mul_le_mul (show subringInProof_16 + 1 ≤ 2 * subringInProof_16 ^ 3 by linarith) (hxk 4 (by norm_num)) (by positivity) (by linarith)
    linarith
  have b2Impl : 240 * subringInProof_16 ^ 3 * x ^ 16 ≤ 240 * subringInProof_16 ^ 3 * x := by
    have := mul_le_mul_of_nonneg_left (hxk 16 (by norm_num)) (by positivity : (0 : ℝ) ≤ 240 * subringInProof_16 ^ 3)
    linarith
  have b3Impl : 2 * (subringInProof_16 + 1) * x ^ 6 ≤ 4 * subringInProof_16 ^ 3 * x := by
    have := mul_le_mul (show subringInProof_16 + 1 ≤ 2 * subringInProof_16 ^ 3 by linarith) (hxk 6 (by norm_num)) (by positivity) (by linarith)
    linarith
  have hsum : x ^ 2 * (inlInr_2 + U0Impl) / 2 + 12 * (hMinInProof_14 * (subringInProof_16 + 1) * x ^ 8 + 20 * subringInProof_16 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * hMinInProof_14) +
      2 * ((subringInProof_16 + 1) * x ^ 8) / x ^ 2 ≤ 269 * subringInProof_16 ^ 3 * x := by
    rw [t3Impl]; linarith
  have c1 : x ≤ x ^ ((1 : ℝ) / 8) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 : ℝ) / 8 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have c2 : x ^ ((1 : ℝ) / 8) ≤ (θ + x) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have c3Impl : subringInProof_16 ^ 3 ≤ subringInProof_16 ^ (10 ^ 6 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hZ1 (show (3 : ℝ) ≤ 10 ^ 6 by norm_num)
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have dvdRflAlg : 0 ≤ (θ + x) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have ofNatCond_2 : 0 ≤ subringInProof_16 ^ 3 := by positivity
  have dvdRflMk : 269 * subringInProof_16 ^ 3 ≤ 10 ^ 6 * subringInProof_16 ^ (10 ^ 6 : ℝ) := by linarith
  have htFinrankBound : 269 * subringInProof_16 ^ 3 * x ≤ 269 * subringInProof_16 ^ 3 * (θ + x) ^ ((1 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left (c1.trans c2) (by positivity)
  have mkHu := mul_le_mul_of_nonneg_right dvdRflMk dvdRflAlg
  linarith

end ArtinLSeries.ResidueInvariance
