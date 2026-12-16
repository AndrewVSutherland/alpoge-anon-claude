module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExpLog

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisBigOperatorsTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem algebraMapBound_16 (a : ℝ) (ha : 0 ≤ a) (cH d K₀ : ℕ) (hd : 1 ≤ d) (realInProof_152 B : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (lo Y algebraMapInProof q : ℝ) (q₀ : ℕ), 1 ≤ lo → lo ≤ Y → Real.log Y ≤ B * Real.log x → algebraMapInProof ^ 10 ≤ Real.log x →
      x ^ 2 ≤ Real.log q → 0 < q → x ^ artinLSeries_40 a cH ≤ q₀ → (q₀ : ℝ) ≤ 2 * x ^ artinLSeries_40 a cH →
      artinLSeries_46 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) ∧ 100 ≤ artinLSeries_46 d q₀ x a ∧
      x ≤ artinLSeries_46 d q₀ x a ∧ algebraMapInProof ^ 10 ≤ artinLSeries_46 d q₀ x a ∧ Real.log lo ≤ Real.sqrt (artinLSeries_46 d q₀ x a) ∧
      Real.log Y ≤ Real.sqrt (artinLSeries_46 d q₀ x a) ∧ 10 * |realInProof_152| * max algebraMapInProof 1 ≤ artinLSeries_46 d q₀ x a ∧ (K₀ : ℝ) < q₀ ∧
      x ≤ q₀ ∧ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ artinLSeries_46 d q₀ x a ∧ ((q₀ : ℝ) ^ 2) ^ d ≤ artinLSeries_46 d q₀ x a ∧
      (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ artinLSeries_46 d q₀ x a ∧ Real.log ((q₀ : ℝ) ^ 2) ≤ artinLSeries_46 d q₀ x a ∧
      (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
  set C := artinLSeries_40 a cH with hCdef
  have hByIdentity_864 : 80 ≤ C := by
    have h0 : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    simp only [hCdef, artinLSeries_40]
    linarith
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hB0 := abs_nonneg B
  have hc0 := abs_nonneg realInProof_152
  set T : ℝ := 4 * |B| + 50 * |realInProof_152| + 4 * C + K₀ + 10 with hT
  refine ⟨T ^ 4, fun x hx lo Y algebraMapInProof q q₀ hlo hLtOfMulLtMulLeft hY hAlgebraMapLeT hq2Impl hq algebraMapInProof_218 algebraMapInProof_200 => ?_⟩
  have hExpBound_10 : 10 ≤ T := by linarith
  have hTT : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hEvalGtInl : T ≤ x := le_trans hTT hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmarkedImpl : (100 : ℝ) ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hExpBound_10 4
    norm_num at h
    linarith
  set t : ℝ := x ^ ((1 : ℝ) / 4) with ht
  have ht0Impl : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have idealMembershipAddBound : t ^ 4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have tendstoFilter_6 : T ≤ t := by
    have h4 : T ^ 4 ≤ t ^ 4 := by rw [idealMembershipAddBound]; exact hx
    exact le_of_pow_le_pow_left₀ (by norm_num) ht0Impl h4
  have hLeTransIdentity_27 : 10 ≤ t := le_trans hExpBound_10 tendstoFilter_6
  have hLogIdentity_8 : Real.log x ≤ 4 * t := by
    rw [← idealMembershipAddBound, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
    push_cast
    linarith
  have hLogEqLogPos_4 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogEqLogLeSubOneOfPos_7 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hSqrtEqPow_2 : Real.sqrt x = t ^ 2 := by
    rw [← idealMembershipAddBound, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hxC : x ≤ x ^ C := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ C := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxq : x ≤ (q₀ : ℝ) := le_trans hxC algebraMapInProof_218
  have hq1Impl : (1 : ℝ) ≤ q₀ := by linarith
  have hExpEqBy_2 : (2 : ℝ) ≤ q₀ := by linarith
  have hNormEqNormPosIff : (0 : ℝ) < q₀ := by linarith
  have hPowEqRpowNonneg_9 : 0 ≤ x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hxa : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have hApproxIdentity : x ≤ x ^ (4 * (a + 30)) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hPowEqOneLePow_99 : (1 : ℝ) ≤ (q₀ : ℝ) ^ (10 * d) := one_le_pow₀ hq1Impl
  have hZImpl : artinLSeries_46 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
  have hxZImpl : x ≤ artinLSeries_46 d q₀ x a :=
    le_trans hApproxIdentity (by rw [hZImpl]; exact le_mul_of_one_le_left hPowEqRpowNonneg_9 hPowEqOneLePow_99)
  have hAlgebraMapIdentity_19 : (q₀ : ℝ) ^ (10 * d) ≤ artinLSeries_46 d q₀ x a := by
    rw [hZImpl]; exact le_mul_of_one_le_right (by positivity) hxa
  have hsZ : t ^ 2 ≤ Real.sqrt (artinLSeries_46 d q₀ x a) := by
    rw [← hSqrtEqPow_2]; exact Real.sqrt_le_sqrt hxZImpl
  have hBt : 4 * |B| ≤ t := by linarith
  have hLogIdentity_73 : B * Real.log x ≤ t ^ 2 := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hLogEqLogPos_4
    have h2 : |B| * Real.log x ≤ |B| * (4 * t) := mul_le_mul_of_nonneg_left hLogIdentity_8 hB0
    have h3 : 4 * |B| * t ≤ t * t := mul_le_mul_of_nonneg_right hBt ht0Impl
    linarith
  have hLogEqLogLeLog_44 : Real.log lo ≤ Real.log Y := Real.log_le_log (by linarith) hLtOfMulLtMulLeft
  have hLoNonneg_2 : 0 ≤ Real.log lo := Real.log_nonneg hlo
  have hE : artinLSeries_46 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := by
    have hPowEqPowLePowLeft_43 : (q₀ : ℝ) ^ (10 * d) ≤ (2 * x ^ C) ^ (10 * d) := pow_le_pow_left₀ hNormEqNormPosIff.le algebraMapInProof_200 _
    have hMulMemLattice : (2 * x ^ C) ^ (10 * d) ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) := by
      rw [mul_pow, Real.rpow_natCast, Real.rpow_mul hx0.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (pow_nonneg (Real.rpow_nonneg hx0.le C) _)
    have hsum : x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30))
        = x ^ (((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
    have hexpImpl : ((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)
        ≤ 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 0 ≤ (d : ℝ) * ((a + 12) * cH) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      have h2 : 0 ≤ ((d : ℝ) - 1) * a := mul_nonneg (by linarith) ha
      simp only [hCdef, artinLSeries_40]
      push_cast
      linarith
    calc artinLSeries_46 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
      _ ≤ (2 * x ^ C) ^ (10 * d) * x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right hPowEqPowLePowLeft_43 hPowEqRpowNonneg_9
      _ ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hMulMemLattice hPowEqRpowNonneg_9
      _ = _ := hsum
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hexpImpl
  have hOneBound_62 : 10 * |realInProof_152| * max algebraMapInProof 1 ≤ artinLSeries_46 d q₀ x a := by
    have hm : max algebraMapInProof 1 ≤ 1 + 4 * t := by
      rcases le_or_gt algebraMapInProof 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h.le]
        have : algebraMapInProof ≤ algebraMapInProof ^ 10 := by
          calc algebraMapInProof = algebraMapInProof ^ 1 := (pow_one _).symm
            _ ≤ algebraMapInProof ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        linarith
    have hct : 50 * |realInProof_152| ≤ t := by linarith
    have h1 : 10 * |realInProof_152| * max algebraMapInProof 1 ≤ 10 * |realInProof_152| * (1 + 4 * t) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : |realInProof_152| * 1 ≤ |realInProof_152| * t := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h3 : 50 * |realInProof_152| * t ≤ t * t := mul_le_mul_of_nonneg_right hct ht0Impl
    have h4 : t * t ≤ x := by
      rw [← idealMembershipAddBound]
      have h5 : (1 : ℝ) ≤ t * t := by nlinarith only [hLeTransIdentity_27]
      have h6Impl := mul_le_mul_of_nonneg_left h5 (mul_nonneg ht0Impl ht0Impl)
      linarith
    linarith
  have hlast : (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
    have hHlast : 0 < lo := by linarith
    have hA0Impl : 0 < (q₀ : ℝ) ^ ⌈x⌉₊ := pow_pos hNormEqNormPosIff _
    have hL0Impl : 0 < lo ^ 3 := pow_pos hHlast 3
    rw [← Real.log_le_log_iff (mul_pos hA0Impl hL0Impl) hq, Real.log_mul hA0Impl.ne' hL0Impl.ne', Real.log_pow,
      Real.log_pow]
    have hn : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
    have hlq : Real.log q₀ ≤ 1 + C * (4 * t) := by
      have h1 : Real.log q₀ ≤ Real.log (2 * x ^ C) := Real.log_le_log hNormEqNormPosIff algebraMapInProof_200
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 C).ne', Real.log_rpow hx0] at h1
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h3 : C * Real.log x ≤ C * (4 * t) := mul_le_mul_of_nonneg_left hLogIdentity_8 (by linarith)
      linarith
    have hLqNonneg : 0 ≤ Real.log q₀ := Real.log_nonneg hq1Impl
    have hScIdentity_5 : Real.log lo ≤ t ^ 2 := by linarith
    have hCt : 1 + C * (4 * t) ≤ t ^ 2 := by
      have h4 : 4 * C + 10 ≤ t := by linarith
      have h5 : (4 * C + 10) * t ≤ t * t := mul_le_mul_of_nonneg_right h4 ht0Impl
      linarith
    have hA : (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * t ^ 2 := by
      calc (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * Real.log q₀ := mul_le_mul_of_nonneg_right hn hLqNonneg
        _ ≤ (x + 1) * t ^ 2 := by
          have hlt : Real.log (q₀ : ℝ) ≤ t ^ 2 := by linarith
          have hx1Impl : (0 : ℝ) ≤ x + 1 := by linarith
          exact mul_le_mul_of_nonneg_left hlt hx1Impl
    have hfin : (x + 1) * t ^ 2 + 3 * t ^ 2 ≤ x ^ 2 := by
      rw [← idealMembershipAddBound]
      have hs0 : (0 : ℝ) ≤ t ^ 2 := by positivity
      have hs : (100 : ℝ) ≤ t ^ 2 := by nlinarith only [hLeTransIdentity_27]
      have e1 : 4 * t ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hs0
      have e2 : t ^ 2 * t ^ 2 ≤ t ^ 2 * t ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) (mul_nonneg hs0 hs0)
        linarith
      have e3Impl : 2 * (t ^ 2 * t ^ 2 * t ^ 2) ≤ t ^ 2 * (t ^ 2 * t ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hs0 hs0) hs0)
      linarith
    push_cast
    linarith
  have h10Impl : (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ artinLSeries_46 d q₀ x a := by
    rw [hZImpl]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1Impl (by omega)) hPowEqRpowNonneg_9
  have h11Impl : ((q₀ : ℝ) ^ 2) ^ d ≤ artinLSeries_46 d q₀ x a := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hq1Impl (by omega)) hAlgebraMapIdentity_19
  have h12 : (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ artinLSeries_46 d q₀ x a := by
    have hdn : d < 2 ^ d := by first | exact Nat.lt_two_pow_self | exact Nat.nLtPow d
    have hd2Impl : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hdn.le
    calc (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ d * (q₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans hd2Impl (pow_le_pow_left₀ (by norm_num) hExpEqBy_2 d)) (by positivity)
      _ = (q₀ : ℝ) ^ (d + 2) := by ring
      _ ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ hq1Impl (by omega)
      _ ≤ artinLSeries_46 d q₀ x a := hAlgebraMapIdentity_19
  have h13 : Real.log ((q₀ : ℝ) ^ 2) ≤ artinLSeries_46 d q₀ x a := by
    have h1 := Real.log_le_sub_one_of_pos (pow_pos hNormEqNormPosIff 2)
    have h2 : (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ hq1Impl (by omega)
    linarith
  refine ⟨hE, by linarith, hxZImpl, by linarith, by linarith, by linarith, hOneBound_62, by linarith, hxq, h10Impl, h11Impl,
    h12, h13, hlast⟩

end ArtinLSeries.IsGaloisBigOperatorsTheory
