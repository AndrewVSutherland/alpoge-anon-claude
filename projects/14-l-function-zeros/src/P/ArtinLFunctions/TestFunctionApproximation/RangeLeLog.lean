module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import P.ArtinLFunctions.TestFunctionApproximation.ExpLeCard
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

set_option maxHeartbeats 800000 in
theorem rangeLeLog_9 {R : ℕ} {Δ ε T c1 C1 δ : ℝ} (hValueNonneg_26 : 0 < Δ) (hLe_59 : Δ ≤ 1 / 4) (hε0 : 0 < ε)
    (hLtInProof_15 : ε < 1 / 8) (hu0 : 1 ≤ 2 * ε * T) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hRT : (R : ℝ) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, 730 * Δ ^ 2 / c1 ^ 2 *
        ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
          ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1) ≤
      6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
        δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  have hT : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith
  have hPoints : ((R : ℝ) - 1) * Δ ≤ T := by
    have : ((R : ℝ) - 1) * Δ = R * Δ - Δ := by ring
    linarith
  have hTuImpl : T / (2 * ε * T) = 1 / (2 * ε) := by
    field_simp
  have hMulEqBy_43 : 2 * ε * T ≤ T / 4 := by
    have := mul_lt_mul_of_pos_right hLtInProof_15 hT
    linarith
  have hsbImpl := subBound_12 (u0 := 2 * ε * T) (by linarith) hValueNonneg_26 hT.le hPoints
  have hsq := rangeLeAdd_5 (u0 := 2 * ε * T) (by linarith) hValueNonneg_26 R
  have constantZeroNumberField := expLeCard_2 hValueNonneg_26 R
  rw [logInProof_27, hTuImpl] at hsbImpl
  set u0 := 2 * ε * T with hSubfieldAlgebraMap
  set M := 1 + 1 / (2 * ε) with hMdefImpl
  set l := Real.log M with starInProof_9
  set A := |C1| with hAEqAdd
  set L := Real.log (2 / ε) with hLdef
  set p := Real.exp (-(ε * T)) with hSpanIdentity
  clear_value u0 M l A L p
  have hClearValue_2 : 0 < u0 := by linarith
  have hA : 0 ≤ A := by
    rw [hAEqAdd]
    exact abs_nonneg _
  have hinv : 4 < 1 / (2 * ε) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have varsX_3 : 5 < M := by
    rw [hMdefImpl]
    linarith
  have hMPos : 0 < M := by linarith
  have hl1Impl : 1 ≤ l := by
    have : Real.exp 1 ≤ M := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) this
      _ = l := starInProof_9.symm
  have hL2 : L ≤ 2 * l := by
    have h1 : 2 / ε ≤ M ^ 2 := by
      have : 2 / ε = 4 * (1 / (2 * ε)) := by
        field_simp
        norm_num
      rw [this, hMdefImpl]
      nlinarith [sq_nonneg (1 / (2 * ε) - 1)]
    calc L = Real.log (2 / ε) := hLdef
      _ ≤ Real.log (M ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * l := by
        rw [Real.log_pow, starInProof_9]
        push_cast
        ring
  have hL0Impl : 0 ≤ L := by
    rw [hLdef]
    exact Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hPowIdentity_32 : ε * L ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / ε by positivity)
    have h2 : ε * (2 / ε) = 2 := by field_simp
    rw [← hLdef] at h1
    nlinarith
  have symplecticGroupInProof_18 : T ≤ u0 * M := by
    have : u0 * M = 2 * ε * T + T := by
      rw [hSubfieldAlgebraMap, hMdefImpl]
      field_simp
    rw [this]
    nlinarith
  have hp1 : p ≤ 1 := by
    rw [hSpanIdentity]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hp0 : 0 < p := by
    rw [hSpanIdentity]
    exact Real.exp_pos _
  have hxp : ε * T * p ≤ 1 := by
    have h1 := Real.add_one_le_exp (ε * T)
    have h2 : Real.exp (ε * T) * p = 1 := by
      rw [hSpanIdentity, ← Real.exp_add]
      simp
    nlinarith
  have hClearValue_3 : Δ ≤ 1 := by linarith
  have htermImpl : ∀ r ∈ Finset.range R,
      730 * Δ ^ 2 / c1 ^ 2 * ((u0 / (u0 + r * Δ)) ^ 2 + ε * p * Real.exp (-((r : ℝ) * Δ / 2))) *
        (A * ((u0 + r * Δ) / 2 + L) + δ * T + 1) ≤
      730 / c1 ^ 2 * (A * u0 / 2 * (Δ * (u0 / (u0 + r * Δ))) +
        (A * L + δ * T + 1) * (Δ * (u0 / (u0 + r * Δ)) ^ 2) +
        (3 * A + δ + 1) * (Δ * Real.exp (-((r : ℝ) * Δ / 2)))) := by
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hr
    have hHaIdentity_2 : (r : ℝ) * Δ + Δ ≤ T := by
      have := mul_le_mul_of_nonneg_right hr' hValueNonneg_26.le
      have h2 : ((r : ℝ) + 1) * Δ = r * Δ + Δ := by ring
      linarith
    have hValueNonneg_37 : 0 ≤ (r : ℝ) * Δ := by positivity
    set x := (r : ℝ) * Δ with hxdef
    set b := u0 / (u0 + x) with hBEqMatrix
    set q := Real.exp (-(x / 2)) with rangePolynomial_2
    have hb0Impl : 0 ≤ b := by positivity
    have hq0Impl : 0 ≤ q := (Real.exp_pos _).le
    have hbx : b ^ 2 * (u0 + x) = u0 * b := by
      have : u0 + x ≠ 0 := by positivity
      rw [hBEqMatrix]
      field_simp
    clear_value x b q
    have hK0 : 0 ≤ A * ((u0 + x) / 2 + L) + δ * T + 1 := by
      have := mul_nonneg hA (show 0 ≤ (u0 + x) / 2 + L by linarith)
      have := mul_nonneg hδ hT.le
      linarith
    have hBoundedDegreeMemUniv : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1) ≤ 3 * A + δ + 1 := by
      have h1 : (u0 + x) / 2 ≤ T := by linarith
      have hεp : 0 ≤ ε * p := mul_nonneg hε0.le hp0.le
      have h2 : ε * p * ((u0 + x) / 2) ≤ 1 := by
        calc ε * p * ((u0 + x) / 2) ≤ ε * p * T := mul_le_mul_of_nonneg_left h1 hεp
          _ = ε * T * p := by ring
          _ ≤ 1 := hxp
      have h3 : ε * p * L ≤ 2 := by
        have : 0 ≤ ε * L := mul_nonneg hε0.le hL0Impl
        calc ε * p * L = p * (ε * L) := by ring
          _ ≤ 1 * (ε * L) := mul_le_mul_of_nonneg_right hp1 this
          _ ≤ 2 := by linarith
      have h4 : ε * p * (δ * T) ≤ δ := by
        calc ε * p * (δ * T) = δ * (ε * T * p) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hxp hδ
          _ = δ := by ring
      have h5 : ε * p ≤ 1 := by
        calc ε * p ≤ ε * 1 := mul_le_mul_of_nonneg_left hp1 hε0.le
          _ ≤ 1 := by linarith
      have h6Impl := mul_le_mul_of_nonneg_left h2 hA
      have h7 := mul_le_mul_of_nonneg_left h3 hA
      have : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)
          = A * (ε * p * ((u0 + x) / 2)) + A * (ε * p * L) + ε * p * (δ * T) + ε * p := by ring
      rw [this]
      linarith
    have hZImpl : 0 ≤ (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1) :=
      mul_nonneg (by positivity) hK0
    have key : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
        A * u0 / 2 * (Δ * b) + (A * L + δ * T + 1) * (Δ * b ^ 2) + (3 * A + δ + 1) * (Δ * q) := by
      have h0 := mul_le_mul_of_nonneg_right hClearValue_3 (mul_nonneg hValueNonneg_26.le hZImpl)
      have h1 : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
          Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by
        calc Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))
            = Δ * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by ring
          _ ≤ 1 * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := h0
          _ = _ := one_mul _
      have h2 : Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) =
          A * Δ / 2 * (b ^ 2 * (u0 + x)) + (A * L + δ * T + 1) * (Δ * b ^ 2) +
            Δ * q * (ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by ring
      have h3 := mul_le_mul_of_nonneg_left hBoundedDegreeMemUniv (show 0 ≤ Δ * q by positivity)
      rw [hbx] at h2
      have h4 : A * Δ / 2 * (u0 * b) = A * u0 / 2 * (Δ * b) := by ring
      have h5 : Δ * q * (3 * A + δ + 1) = (3 * A + δ + 1) * (Δ * q) := by ring
      linarith
    calc 730 * Δ ^ 2 / c1 ^ 2 * (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)
        = 730 / c1 ^ 2 * (Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
  have hsum := Finset.sum_le_sum htermImpl
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  refine hsum.trans ?_
  have hc : 0 ≤ 730 / c1 ^ 2 := by positivity
  rw [show 6570 / c1 ^ 2 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0) =
    730 / c1 ^ 2 * (9 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc
  have hc2Impl : 0 ≤ A * L + δ * T + 1 := by
    have := mul_nonneg hA hL0Impl
    have := mul_nonneg hδ hT.le
    linarith
  have hc3 : 0 ≤ 3 * A + δ + 1 := by linarith
  have t1 := mul_le_mul_of_nonneg_left hsbImpl (show 0 ≤ A * u0 / 2 by positivity)
  have t2 := mul_le_mul_of_nonneg_left hsq hc2Impl
  have t3Impl := mul_le_mul_of_nonneg_left constantZeroNumberField hc3
  rw [Finset.mul_sum] at t1 t2 t3Impl
  refine le_trans (add_le_add (add_le_add t1 t2) t3Impl) ?_
  have hAlgebraMapNeZero : 0 ≤ l := by linarith
  have hul : u0 ≤ u0 * l := le_mul_of_one_le_right hClearValue_2.le hl1Impl
  have hs1 : Δ + u0 * l ≤ 5 / 4 * (u0 * l) := by linarith
  have u1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ A * u0 / 2 by positivity)
  have hCoeffMemL : A * L ≤ A * (2 * l) := mul_le_mul_of_nonneg_left hL2 hA
  have hTBound_4 : δ * T ≤ δ * (u0 * M) := mul_le_mul_of_nonneg_left symplecticGroupInProof_18 hδ
  have hs2Impl : Δ + u0 ≤ 5 / 4 * u0 := by linarith
  have hC2NeNonZeroDivisors : 0 ≤ A * (2 * l) + δ * (u0 * M) + 1 := by
    have := mul_nonneg hA (show 0 ≤ 2 * l by linarith)
    have := mul_nonneg hδ (mul_nonneg hClearValue_2.le hMPos.le)
    linarith
  have primrecGtUnpair : (A * L + δ * T + 1) * (Δ + u0) ≤ (A * (2 * l) + δ * (u0 * M) + 1) * (5 / 4 * u0) :=
    mul_le_mul (by linarith) hs2Impl (by linarith) hC2NeNonZeroDivisors
  have wittVector : (3 * A + δ + 1) * (Δ + 2) ≤ (3 * A + δ + 1) * (9 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hc3
  have hu2 : u0 ≤ u0 ^ 2 := by
    calc u0 = u0 * 1 := (mul_one _).symm
      _ ≤ u0 * u0 := mul_le_mul_of_nonneg_left hu0 hClearValue_2.le
      _ = u0 ^ 2 := (sq u0).symm
  have hPowEqPowLtOne_4 : 1 ≤ u0 ^ 2 := by linarith
  have f1 : A * l * u0 ≤ A * l * u0 ^ 2 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hA hAlgebraMapNeZero)
  have f2 : A ≤ A * u0 := le_mul_of_one_le_right hA hu0
  have hPowEqLeMulOfOneLeRight_6 : u0 ^ 2 ≤ u0 ^ 2 * M := le_mul_of_one_le_right (by positivity) (by linarith)
  have hPowIdentity_895 : 1 ≤ u0 ^ 2 * M := by linarith
  have f3Impl : δ ≤ δ * (u0 ^ 2 * M) := le_mul_of_one_le_right hδ hPowIdentity_895
  have f4 : 0 ≤ A * l * u0 ^ 2 := by positivity
  have f5 : 0 ≤ δ * (u0 ^ 2 * M) := by positivity
  have pairIdentity_2 : 0 ≤ A * u0 := by positivity
  linarith

end ArtinLSeries.IntervalIntegralEVariationOnTheory
