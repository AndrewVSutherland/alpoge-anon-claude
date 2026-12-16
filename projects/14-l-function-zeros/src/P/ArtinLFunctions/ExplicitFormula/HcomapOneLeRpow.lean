module

public import P.ArtinLFunctions.ExplicitFormula.AddIdentity
public import P.ArtinLFunctions.ExplicitFormula.HasSumGtIntegral
public import P.ArtinLFunctions.ExplicitFormula.CardCoefEqCard
public import P.ArtinLFunctions.ExplicitFormula.HLeCardCoef
public import P.ArtinLFunctions.ExplicitFormula.PrimeLog

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem hcomapOneLeRpow (hsh : ZeroFreeHalfPlane.PrimeCondition_3 sh) (hD : Nonempty (MatrixInProof_3 sh)) : IicPrimeCardCondition sh := by
  obtain ⟨D⟩ := hD
  intro K0
  obtain ⟨C1, hcomapImpl⟩ := hLeHasSum hsh K0
  obtain ⟨C2Impl, submoduleMatrix_8⟩ := D.hLeCardCoef
  refine ⟨120 * |C1| + |C2Impl| + 1, fun σ ξ hξ => ?_⟩
  have hValueNeZero_17 : 0 < ξ := by linarith
  set h : ℝ := ξ ^ (17 / 20 : ℝ) with hHEqSum
  have dirInProof_14 : 1 ≤ h := Real.one_le_rpow hξ (by norm_num)
  have hh : 0 < h := by linarith
  have hHBound_3 : h ≤ ξ := by
    calc h ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
      _ = ξ := Real.rpow_one ξ
  set z : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.cardCoef σ ξ h (2 + t * I) with hz
  set J : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.cardCoef σ ξ h (3 / 5 + t * I) with hJImpl
  have hP := D.hasSumGtIntegral hsh σ hValueNeZero_17 hh
  have hP' : HasSum (fun pj : ℕ × ℕ => primeLog_2 sh σ pj * maxMin_10 ξ h ((pj.1 : ℝ) ^ pj.2))
      z.re := by
    have := Complex.reCLM.hasSum hP
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
    exact this
  have hzJ : z = artinLSeries_17 ξ h 1 / Fintype.card G + J := D.cardCoefEqCard σ hValueNeZero_17 hh
  have hCardIdentity_37 : z.re = (ξ + h / 2) / Fintype.card G + J.re := by
    have e : artinLSeries_17 ξ h 1 / (Fintype.card G : ℂ) =
        (((ξ + h / 2) / Fintype.card G : ℝ) : ℂ) := by
      rw [addIdentity_539 hh.ne']
      push_cast
      ring
    rw [hzJ, Complex.add_re, e, Complex.ofReal_re]
  have hc := hcomapImpl σ ξ h z.re hξ hh hHBound_3 hP'
  have hl := submoduleMatrix_8 σ ξ h hξ hh hHBound_3
  have hG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h5 : 0 ≤ ξ ^ (1 / 20 : ℝ) := Real.rpow_nonneg hValueNeZero_17.le _
  have differentiableOnEqExp : Real.log (2 + ξ) ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 + ξ) (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 : (2 + ξ) ^ (1 / 20 : ℝ) ≤ (3 * ξ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (3 * ξ) ^ (1 / 20 : ℝ) = (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) hValueNeZero_17.le
    have h4 : (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have h6Impl : (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) / (1 / 20) =
        20 * ((3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ)) := by ring
    calc Real.log (2 + ξ) ≤ (2 + ξ) ^ (1 / 20 : ℝ) / (1 / 20) := h1
      _ ≤ (3 * ξ) ^ (1 / 20 : ℝ) / (1 / 20) := (div_le_div_iff_of_pos_right (by norm_num)).2 h2
      _ ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
          rw [h3, h6Impl]
          nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  have e1 : h * ξ ^ (1 / 20 : ℝ) = ξ ^ (9 / 10 : ℝ) := by
    rw [hHEqSum, ← Real.rpow_add hValueNeZero_17]
    norm_num
  have e2 : ξ ^ (8 / 5 : ℝ) / h = ξ ^ (3 / 4 : ℝ) := by
    rw [hHEqSum, ← Real.rpow_sub hValueNeZero_17]
    norm_num
  have e3Impl : ξ ^ (3 / 4 : ℝ) ≤ ξ ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have e4 : h ≤ ξ ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have hX : 0 ≤ ξ ^ (8 / 5 : ℝ) := Real.rpow_nonneg hValueNeZero_17.le _
  have hLogNonneg : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  have b1Impl : |iicPrime sh K0 σ ξ - z.re| ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
    calc |iicPrime sh K0 σ ξ - z.re| ≤ C1 * (h + 1) * Real.log (2 + ξ) := hc
      _ ≤ |C1| * (h + 1) * Real.log (2 + ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) (by linarith))
            hLogNonneg
      _ ≤ |C1| * (2 * h) * (60 * ξ ^ (1 / 20 : ℝ)) := by
          gcongr
          linarith
      _ = 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
          rw [← e1]
          ring
  have b2Impl : |z.re - ξ / Fintype.card G| ≤ ξ ^ (9 / 10 : ℝ) + |C2Impl| * ξ ^ (9 / 10 : ℝ) := by
    have e5 : z.re - ξ / Fintype.card G = h / 2 / Fintype.card G + J.re := by
      rw [hCardIdentity_37]
      ring
    have e6 : |h / 2 / Fintype.card G| ≤ h := by
      rw [abs_of_nonneg (by positivity)]
      calc h / 2 / Fintype.card G ≤ h / 2 := div_le_self (by positivity) hG
        _ ≤ h := by linarith
    have e7Impl : |J.re| ≤ |C2Impl| * ξ ^ (9 / 10 : ℝ) := by
      calc |J.re| ≤ ‖J‖ := Complex.abs_re_le_norm J
        _ ≤ C2Impl * ξ ^ (8 / 5 : ℝ) / h := hl
        _ ≤ |C2Impl| * ξ ^ (8 / 5 : ℝ) / h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2Impl) hX) hh.le
        _ = |C2Impl| * ξ ^ (3 / 4 : ℝ) := by rw [mul_div_assoc, e2]
        _ ≤ |C2Impl| * ξ ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left e3Impl (abs_nonneg C2Impl)
    rw [e5]
    calc |h / 2 / Fintype.card G + J.re| ≤ |h / 2 / Fintype.card G| + |J.re| := abs_add_le _ _
      _ ≤ ξ ^ (9 / 10 : ℝ) + |C2Impl| * ξ ^ (9 / 10 : ℝ) := add_le_add (e6.trans e4) e7Impl
  calc |iicPrime sh K0 σ ξ - ξ / Fintype.card G|
      ≤ |iicPrime sh K0 σ ξ - z.re| + |z.re - ξ / Fintype.card G| := abs_sub_le _ _ _
    _ ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) + (ξ ^ (9 / 10 : ℝ) + |C2Impl| * ξ ^ (9 / 10 : ℝ)) :=
        add_le_add b1Impl b2Impl
    _ = (120 * |C1| + |C2Impl| + 1) * ξ ^ (9 / 10 : ℝ) := by ring

end ArtinLSeries
