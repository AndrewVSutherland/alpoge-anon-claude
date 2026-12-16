module
public import P.RationalPointApproximation.LogPowerBounds.LogLePow2
public import P.RationalPointApproximation.LogPowerBounds.LogLePow
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
namespace InvMulEqDivMulNonposOfNonnegOfTheory

theorem algebraMapLePow_5 {S G L l B Q Λ k R d algebraMapInProof : ℝ} (hS : 100 ≤ S) (hSLeSubmoduleCompletion : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (hBallMembership : L ^ 40 ≤ S) (hL : 2 ≤ L) (hk1Impl : 1 ≤ k) (hKStrictBound : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (hl1Impl : 1 ≤ l) (hPowLeG_3 : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (hLogLePow_12 : Real.log Q ≤ S ^ (1 / 4 : ℝ)) (hd0Impl : 0 ≤ d) (hdc : d ≤ algebraMapInProof) (hAlgebraMapLeS : algebraMapInProof ^ 10 ≤ S) :
    (k + 1) * (d * (4 * (k * R + 1) * (algebraMapInProof / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have hZeroLocusDistinct : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans hSLeSubmoduleCompletion
  have hScEqLeTrans : 100 ≤ G := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hG0Impl : 0 ≤ G := by linarith
  have hL1Impl : 1 ≤ L := by linarith
  have monicInProof_37 : L ≤ G := ((le_self_pow₀ hL1Impl (by norm_num)).trans hBallMembership).trans hZeroLocusDistinct
  have hLeSelfPowIdentity_13 : l ≤ G := (le_self_pow₀ hl1Impl (by norm_num)).trans hPowLeG_3
  have hk0Impl : 0 ≤ k := by linarith
  have hR0Impl : 0 ≤ R := by linarith
  have hAlgebraMapNeZero : 0 ≤ l := by linarith
  have hG2Impl : G ^ 2 = G * G := by ring
  have hKMembership_2 : k ≤ G ^ 2 := hKStrictBound.trans (pow_le_pow_left₀ (by linarith) monicInProof_37 2)
  have hAlgebraMapEqLL : l * L ^ 2 ≤ G ^ 3 := by
    have h1 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) monicInProof_37 2
    calc l * L ^ 2 ≤ G * G ^ 2 := mul_le_mul hLeSelfPowIdentity_13 h1 (by positivity) hG0Impl
      _ = G ^ 3 := by ring
  have hG3 : 1 ≤ G ^ 3 := one_le_pow₀ hG1Impl
  have hPowEqBy_149 : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul hScEqLeTrans hScEqLeTrans (by norm_num) hG0Impl
    linarith
  have isOfFinAddOrderInProof_5 : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hPowEqBy_149 (by positivity : (0 : ℝ) ≤ G ^ 3)
    have h5 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
    rw [h5]; linarith
  have hK1 : 1 ≤ k * R + 1 := by have := mul_nonneg hk0Impl hR0Impl; linarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := mul_le_mul hKMembership_2 isOfFinAddOrderInProof_5 hR0Impl (by positivity)
        _ = G ^ 7 := by ring
    have h8Impl : G ^ 8 = G * G ^ 7 := by ring
    have hTwoEqPowLeOne : 1 ≤ G ^ 7 := one_le_pow₀ hG1Impl
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [h8Impl]; linarith
  have hPowEqBy_286 : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ hG1Impl
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]; linarith
  have hlB : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB hAlgebraMapNeZero
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := mul_le_mul hPowLeG_3 hZeroLocusDistinct (by linarith) hG0Impl
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left hlB hk0Impl
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right hKMembership_2 (by positivity)
      _ = G ^ 4 := by ring
  have logInProof_152 : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := by
    have hpos : 0 ≤ 2 * k * (k * R + 1) := by positivity
    have hb : 2 * k * (k * R + 1) ≤ G ^ 11 := by
      have h10Impl : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul hKMembership_2 hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) h10Impl (by positivity) hG0Impl
        _ = G ^ 11 := by ring
    exact (Real.log_le_self hpos).trans hb
  have hLogEqBy_143 : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have hLogEqMulNonneg : Real.log k ≤ G ^ 2 := (Real.log_le_self hk0Impl).trans hKMembership_2
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have liftInProof_38 : G ≤ G ^ 11 := le_self_pow₀ hG1Impl (by norm_num)
    have hFinrankEqBy_3 : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]; linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have hZImpl : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have pointsInProof_17 : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [pointsInProof_17]; linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    have hA : 2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k)) ≤ 2000 * G ^ 45 := by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left hZImpl (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring
    have hA' : 4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) ≤ 8000 * G ^ 53 := by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hPowEqDivLeSelf : 0 < S ^ 9 := by positivity
  have hcSImpl : algebraMapInProof ≤ S := by
    rcases le_or_gt algebraMapInProof 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hAlgebraMapLeS
  have hc0 : 0 ≤ algebraMapInProof := hd0Impl.trans hdc
  have rangeConst : d * algebraMapInProof / 1000 ≤ G ^ 2 := by
    have h1 : d * algebraMapInProof ≤ S * S := mul_le_mul (hdc.trans hcSImpl) hcSImpl hc0 (by linarith)
    have h2 : S * S ≤ G ^ 2 := by
      rw [sq]; exact mul_le_mul hZeroLocusDistinct hZeroLocusDistinct (by linarith) hG0Impl
    have h3 : 0 ≤ d * algebraMapInProof := mul_nonneg hd0Impl hc0
    linarith
  have hfin : G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ Λ := by
    have h9Impl : S ^ 9 ≤ G ^ 9 := pow_le_pow_left₀ (by linarith) hZeroLocusDistinct 9
    have hPowIdentity_343 : 8000 ≤ G ^ 2 := by linarith
    calc G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ G ^ 2 * (G ^ 2 * G ^ 56) * G ^ 9 := by gcongr
      _ = G ^ 69 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hG1Impl (by norm_num)
      _ ≤ Λ := hΛ
  have hC0NeDivNeZero : 0 ≤ d * algebraMapInProof / 1000 := by have := mul_nonneg hd0Impl hc0; linarith
  have key : d * algebraMapInProof / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ G ^ 2 * (8000 * G ^ 56) := by
    rcases le_total 0 ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) with h | h
    · exact mul_le_mul rangeConst hN h (by positivity)
    · have h1 : d * algebraMapInProof / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0NeDivNeZero h
      have h2 : 0 ≤ G ^ 2 * (8000 * G ^ 56) := by positivity
      linarith
  have hrw : (k + 1) * (d * (4 * (k * R + 1) * (algebraMapInProof / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) =
      d * algebraMapInProof / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ := by ring
  rw [hrw, div_le_iff₀ hValueNonneg_23, inv_mul_eq_div, le_div_iff₀ hPowEqDivLeSelf]
  calc _ ≤ G ^ 2 * (8000 * G ^ 56) * S ^ 9 := mul_le_mul_of_nonneg_right key hPowEqDivLeSelf.le
    _ ≤ Λ := hfin

theorem algebraMapLePow_4 {S L l a lq k R d algebraMapInProof : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hBallMembership : L ^ 42 ≤ S) (hl : S ^ 60 ≤ l)
    (hLogLeL_2 : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (hq0Impl : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (hk3 : 3 ≤ k) (hKStrictBound : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4)
    (hd1Impl : 1 ≤ d) (hdc : d ≤ algebraMapInProof) (hAlgebraMapLeT : algebraMapInProof ≤ L) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + algebraMapInProof * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 42 := by
  have hValueNonneg_95 : L ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hBallMembership
  have h0 := ZeroFreeHalfPlane.logLePow_19 hS hL hValueNonneg_95 hl hLogLeL_2 ha0 ha hq0Impl hq hk3 hKStrictBound hR1 hR
  have hl1Impl : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hl
  have existsDenCast : 0 < k * l := by positivity
  rw [div_le_iff₀ existsDenCast] at h0 ⊢
  have hT : 0 ≤ 20 * k ^ 2 * (l * a + 4) * (l + l * a + 4) := by positivity
  have pointsInProof_13 : 36 ≤ 4 * k ^ 2 * R := by nlinarith
  have logInProof_152 : 1 ≤ Real.log (4 * k ^ 2 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLogEqBy : Real.log (4 * d * k ^ 2 * R) = Real.log (4 * k ^ 2 * R) + Real.log d := by
    rw [show 4 * d * k ^ 2 * R = (4 * k ^ 2 * R) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have hLogEqLogNonneg_31 : 0 ≤ Real.log d := Real.log_nonneg hd1Impl
  have hLdNonneg : Real.log d ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc0 : 0 ≤ algebraMapInProof := by linarith
  have hA : algebraMapInProof * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ 2000 * L ^ 2 * Real.log (4 * k ^ 2 * R) := by
    have h1 : algebraMapInProof * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ L * (Real.log (4 * k ^ 2 * R) + L) :=
      mul_le_mul hAlgebraMapLeT (by linarith) (by positivity) (by linarith)
    have h2 : L * Real.log (4 * k ^ 2 * R) ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by
      have : L ≤ L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : L ^ 2 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := le_mul_of_one_le_right (by positivity) logInProof_152
    have h4 : 0 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by positivity
    nlinarith
  have hk0Impl : 0 ≤ k ^ 3 * R ^ 2 := by positivity
  have hB' : algebraMapInProof * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R) ≤
      L ^ 2 * (2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by
    rw [hLogEqBy]
    calc algebraMapInProof * k ^ 3 * R ^ 2 * (Real.log (4 * k ^ 2 * R) + Real.log d)
        = k ^ 3 * R ^ 2 * (algebraMapInProof * (Real.log (4 * k ^ 2 * R) + Real.log d)) := by ring
      _ ≤ k ^ 3 * R ^ 2 * (2000 * L ^ 2 * Real.log (4 * k ^ 2 * R)) := mul_le_mul_of_nonneg_left hA hk0Impl
      _ = _ := by ring
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hC : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤
      L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4))) :=
    le_mul_of_one_le_left (mul_nonneg hq0Impl hT) hL2
  calc _ ≤ L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) +
        2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by linarith
    _ ≤ L ^ 2 * (l * L ^ 40 * (k * l)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = l * L ^ 42 * (k * l) := by ring

end InvMulEqDivMulNonposOfNonnegOfTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
