module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.KeyMvPolynomial
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.PairwiseGtIsCoprime
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.LamNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem logLeElimInr {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : elimInr_12 a₀ y m * natAbsPrimeFactors_5 a₀ y m = y.natAbs) (hc : natAbsPrimeFactors_5 a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ intLogHeight (elimInr_12 a₀ y m : ℤ) := by
  have hLiouville_3 : (0 : ℝ) < y := by exact_mod_cast hy
  have hnatImpl : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((elimInr_12 a₀ y m : ℕ) : ℝ) * (natAbsPrimeFactors_5 a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, hnatImpl, abs_of_pos hLiouville_3]
  have hc1 : natAbsPrimeFactors_5 a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have hByIdentity_94 : ((natAbsPrimeFactors_5 a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← hnatImpl]
    exact_mod_cast hc1
  have hcpos : 0 < ((natAbsPrimeFactors_5 a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (natAbsPrimeFactors_5 a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR hLiouville_3.ne
    · exact_mod_cast h0
  have hValuationEqZeroLtIff_2 : 0 < ((elimInr_12 a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (elimInr_12 a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR hLiouville_3.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((elimInr_12 a₀ y m : ℕ) : ℝ) := by
    have : 0 < elimInr_12 a₀ y m := by exact_mod_cast hValuationEqZeroLtIff_2
    exact_mod_cast this
  have hlu : intLogHeight (elimInr_12 a₀ y m : ℤ) = Real.log ((elimInr_12 a₀ y m : ℕ) : ℝ) := by
    rw [intLogHeight, Int.cast_natCast, abs_of_pos hValuationEqZeroLtIff_2, max_eq_right hu1]
  have hLogBound_51 : Real.log y = Real.log ((elimInr_12 a₀ y m : ℕ) : ℝ) + Real.log ((natAbsPrimeFactors_5 a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul hValuationEqZeroLtIff_2.ne' hcpos.ne', hyR]
  have hlc : Real.log ((natAbsPrimeFactors_5 a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos hByIdentity_94
  rw [hlu]
  linarith

theorem logBound_678 {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : natAbsPrimeFactors_4 a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / natAbsPrimeFactors_4 a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (natAbsPrimeFactors_4 a₀ y m) := by
  have hnatImpl : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have hSqrtPosIdentity : 0 < natAbsPrimeFactors_4 a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have hCastPosIdentity : 0 < m.natAbs / natAbsPrimeFactors_4 a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have hMulLeM : ((natAbsPrimeFactors_4 a₀ y m : ℕ) : ℝ) * ((m.natAbs / natAbsPrimeFactors_4 a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, hnatImpl]
  have hNatAbsEqBy_5 : ((m.natAbs / natAbsPrimeFactors_4 a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← hnatImpl]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have hSMemR : (0 : ℝ) < (natAbsPrimeFactors_4 a₀ y m : ℕ) := by exact_mod_cast hSqrtPosIdentity
  have hNatAbsIdentity_8 : (0 : ℝ) < ((m.natAbs / natAbsPrimeFactors_4 a₀ y m : ℕ) : ℝ) := by exact_mod_cast hCastPosIdentity
  have h1 : Real.log |(m : ℝ)| = Real.log ((natAbsPrimeFactors_4 a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs / natAbsPrimeFactors_4 a₀ y m : ℕ) : ℝ) := by
    rw [← hMulLeM, Real.log_mul hSMemR.ne' hNatAbsIdentity_8.ne']
  have h2 : Real.log ((m.natAbs / natAbsPrimeFactors_4 a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hNatAbsIdentity_8 hNatAbsEqBy_5
  linarith

set_option maxHeartbeats 400000 in
theorem hmByC : MinConditionCondition := by
  intro hM hS hT hE hFG matrixCondition_92 n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF hValueNeZero_50 x y hx hy hxy hxH fractionInProof hm cardUnionLe_2
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, optionEquivLeftEqAeval_2 F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, hmdImpl⟩ : ∃ m : ℤ, optionEquivLeftEqAeval_2 F x y = m := ⟨_, rfl⟩
  have hLiouville_4 : a₀ ≠ 0 := ha₀ ▸ hValueNeZero_50
  have hm' : m ≠ 0 := hmdImpl ▸ hm
  by_contra hcon
  push Not at hcon
  rw [hmdImpl] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, hzeroZMOD, hn0Impl, _, hhk, hHzeroZMODHG, hdk, hrk, aevalCoeff_5, hdt, hr2Impl, _, hIsRootEqMemRoots, hHzeroZMODHG_2, _⟩ := hG'
  have hk1Impl : 1 ≤ k := by omega
  have hk2Impl : 2 ≤ k := by omega
  have hAddIdentity_47 : d ≤ k := by omega
  have hPowIdentity_400 : r ^ 2 + 1 ≤ k := by linarith
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hValueEqZero_15 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hAddIdentity_104 : ((K : ℝ) + e) ≤ k := by exact_mod_cast hHzeroZMODHG
  have hAddEqHzeroZMOD_2 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hValueNeZero_50 (by simp [optionEquivLeftEqAeval_2])
  have hL1Impl : 1 ≤ IsOpenIsConnectedCondition F := oneBound_28 hF0
  obtain ⟨linearMapFstAdd, hLogInProof_19⟩ : ∃ linearMapFstAdd : ℝ, linearMapFstAdd = Real.log (IsOpenIsConnectedCondition F) := ⟨_, rfl⟩
  have hLogNonnegIdentity_5 : 0 ≤ linearMapFstAdd := hLogInProof_19 ▸ Real.log_nonneg hL1Impl
  obtain ⟨H, differentiableOnBall_4⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← differentiableOnBall_4] at cardUnionLe_2 hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hAevalIdentity_5 : H ≤ x := differentiableOnBall_4 ▸ min_le_left _ _
  have polynomialEval_20 : H ≤ y := differentiableOnBall_4 ▸ min_le_right _ _
  have expInProof_149 : 1 ≤ H := differentiableOnBall_4 ▸ le_min hx1 hy1
  have hH0 : 0 < H := by linarith
  have hAddEqBy_78 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [differentiableOnBall_4, h2]
      nlinarith
    · rw [differentiableOnBall_4, h2]
      exact h1
  have hAddEqBy_9 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast fractionInProof
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [differentiableOnBall_4, h2]
      exact h1
    · rw [differentiableOnBall_4, h2]
      nlinarith
  obtain ⟨logInProof_23, hLogInProof_9⟩ : ∃ logInProof_23 : ℝ, logInProof_23 = Real.log H := ⟨_, rfl⟩
  rw [← hLogInProof_9] at cardUnionLe_2 hcon
  unfold arithmeticRoth_10 at cardUnionLe_2
  push_cast at cardUnionLe_2
  rw [← hLogInProof_19] at cardUnionLe_2
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at cardUnionLe_2
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * linearMapFstAdd = (k : ℝ) * k * linearMapFstAdd + 2 * k * linearMapFstAdd + linearMapFstAdd := by rw [hcd]; ring
  have hTotalDegreeLePow : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have hAddEqCastNonneg : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hJcImpl : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 hAddEqCastNonneg
  have hQc : (Q : ℝ) * linearMapFstAdd * 1 ≤ Q * linearMapFstAdd * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hAevalGtElim hLogNonnegIdentity_5)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg hAevalGtElim hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * linearMapFstAdd := mul_nonneg (mul_nonneg hAddEqCastNonneg hc0) hLogNonnegIdentity_5
  have hn3 : (0 : ℝ) ≤ Q * c * linearMapFstAdd := mul_nonneg (mul_nonneg hAevalGtElim hc0) hLogNonnegIdentity_5
  have hLeTransIdentity : (0 : ℝ) ≤ c * linearMapFstAdd := mul_nonneg hc0 hLogNonnegIdentity_5
  have hPowEqLeTrans_12 : (0 : ℝ) ≤ J₀ * c := mul_nonneg hAddEqCastNonneg hc0
  have hbig : c * (1 + linearMapFstAdd) ≤ logInProof_23 := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ logInProof_23 := by linarith
  have hQl : (Q : ℝ) * linearMapFstAdd ≤ logInProof_23 := by linarith
  have hLogIdentity_170 : 1 ≤ logInProof_23 := by linarith
  have hLogEqLogNonneg_48 : 0 < logInProof_23 := by linarith
  have hImPosIdentity : (0 : ℝ) ≤ (k : ℝ) * k * linearMapFstAdd := by positivity
  have hLogIdentity_264 : (k : ℝ) * k + 2 * k * linearMapFstAdd ≤ logInProof_23 := by linarith
  have hMulEqLeMulOfOneLeLeft_23 : linearMapFstAdd ≤ (k : ℝ) * linearMapFstAdd := le_mul_of_one_le_left hLogNonnegIdentity_5 (by exact_mod_cast hk1Impl)
  have hLdNonneg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hLogEqLogNonneg_31 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hLogEqBy_5 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → intLogHeight v ≤ Real.log ((d : ℝ) + 2) + logInProof_23 := by
    intro v hv1 hvH
    have hv0Impl : (0 : ℝ) < v := by linarith
    have hvne : v ≠ 0 := by exact_mod_cast hv0Impl.ne'
    have hd2Impl : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.logIdentity_9 hvne, abs_of_pos hv0Impl, hLogInProof_9, ← Real.log_mul hd2Impl hH0.ne']
    exact Real.log_le_log hv0Impl hvH
  have hLogEqBy_156 : ∀ v : ℤ, H ≤ (v : ℝ) → logInProof_23 ≤ intLogHeight v := by
    intro v hvImpl
    have hv0Impl : (0 : ℝ) < v := by linarith
    have hvne : v ≠ 0 := by exact_mod_cast hv0Impl.ne'
    rw [Liouville.logIdentity_9 hvne, abs_of_pos hv0Impl, hLogInProof_9]
    exact Real.log_le_log hH0 hvImpl
  have hLogLeLx := hLogEqBy_5 x hx1 hAddEqBy_78
  have hLogBound_51 := hLogEqBy_5 y hy1 hAddEqBy_9
  have hLhsIdentity := hLogEqBy_156 x hAevalIdentity_5
  have hLiouville := hLogEqBy_156 y polynomialEval_20
  obtain ⟨J, hJdImpl⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * logInProof_23 := ⟨_, rfl⟩
  have hJ0Impl : 0 < J := by
    rw [hJdImpl]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this hLogEqLogNonneg_48
  have extInProof_18 : J / 4 = ((d : ℝ) + 2) * logInProof_23 := by rw [hJdImpl]; ring
  have hLogEqBy_186 : logInProof_23 ≤ J := by
    have := mul_nonneg hd0Impl hLogEqLogNonneg_48.le
    rw [hJdImpl]; linarith
  obtain ⟨lam, hLamIdentity_17⟩ : ∃ lam : ℝ, lam = logInProof_23 / J := ⟨_, rfl⟩
  obtain ⟨s, hsdImpl⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdImpl]; positivity
  have hLamNonneg_2 : 0 ≤ lam := by
    rw [hLamIdentity_17]
    exact div_nonneg hLogEqLogNonneg_48.le hJ0Impl.le
  obtain ⟨w, hWLeD⟩ : ∃ w : ℝ, w = s * logInProof_23 := ⟨_, rfl⟩
  have hAddEqLog : ((K : ℝ) + e) * w = logInProof_23 := by
    rw [hWLeD, hsdImpl]
    field_simp
  have hw0 : 0 ≤ w := by rw [hWLeD]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + linearMapFstAdd) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + linearMapFstAdd)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right hAddIdentity_104 hw0
      linarith
    exact le_of_mul_le_mul_left h1 hk0Impl
  have hd1Impl : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, hLogInProof_17⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have hLiouvilleIdentity_2 : intLogHeight m = lm := by rw [hLogInProof_17]; exact Liouville.logIdentity_9 hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have hLmNonneg : 0 ≤ lm := hLogInProof_17 ▸ Real.log_nonneg hm1
  have hLogEqBy_253 : lm ≤ linearMapFstAdd + d * Real.log ((d : ℝ) + 2) + d * logInProof_23 := by
    have hClosedBallMembership : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact hAddEqBy_78
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact hAddEqBy_9
    have h1 := powBoundInProof_911 hF.1 hxa hya
    rw [hmdImpl] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos hL1Impl).ne' (pow_pos hClosedBallMembership _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' hH0.ne'] at h2
    rw [hLogInProof_17, hLogInProof_19, hLogInProof_9]
    linarith
  have hAddEqBy_136 : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) hk0Impl.le
  have hLogEqMulLeMulOfNonnegLeft_11 : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hLdNonneg hd0Impl
  have hLogIdentity_252 : lm ≤ ((d : ℝ) + 1) * logInProof_23 := by linarith
  have hLiouville_5 : lm ≤ J / 4 := by rw [extInProof_18]; linarith
  have hLogEqBy_347 : lm ≤ d * (1 + s) * logInProof_23 := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + linearMapFstAdd)) ≤ d * w := mul_le_mul_of_nonneg_left hwk hd0Impl
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this hd0Impl
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * linearMapFstAdd := by positivity
    have h4 : linearMapFstAdd ≤ d * linearMapFstAdd := le_mul_of_one_le_left hLogNonnegIdentity_5 hd1Impl
    have h5 : d * (1 + s) * logInProof_23 = d * logInProof_23 + d * w := by rw [hWLeD]; ring
    rw [h5]
    linarith
  have inlInr : 0 ≤ heightOneSpectrumValuation (n - 1) m := by
    unfold heightOneSpectrumValuation
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have hMulEqBy_192 : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hLogEqLogNonneg_48
    linarith
  have hSqrtBound_3 : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hAddIdentity_194 : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast hIsRootEqMemRoots
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right hSqrtBound_3 hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have sqrtLog_7 : (n : ℝ) / r * lm ≤ β / 2 * logInProof_23 := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * logInProof_23) :=
      mul_le_mul_of_nonneg_left hLogIdentity_252 (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * logInProof_23) = (n : ℝ) / r * ((d : ℝ) + 1) * logInProof_23 := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 hLogEqLogNonneg_48.le
    linarith
  obtain ⟨la, hSubringIdentityNeValuation⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have ha1Impl : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs hLiouville_4
    exact_mod_cast this
  have hALeL : |(a₀ : ℝ)| ≤ IsOpenIsConnectedCondition F := by
    have h1 := powBoundInProof_911 (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have hLamNeZero : 0 ≤ la := hSubringIdentityNeValuation ▸ Real.log_nonneg ha1Impl
  have hLogLeLogIdentity : la ≤ linearMapFstAdd := by rw [hSubringIdentityNeValuation, hLogInProof_19]; exact Real.log_le_log (lt_of_lt_of_le one_pos ha1Impl) hALeL
  have hla : 2 * (k : ℝ) * la ≤ logInProof_23 := by
    have h1 : (k : ℝ) * la ≤ k * linearMapFstAdd := mul_le_mul_of_nonneg_left hLogLeLogIdentity hk0Impl.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  obtain ⟨hu, hcd, hNeHm, hmqImpl, _⟩ := hS a₀ y m hLiouville_4 hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [hmdImpl]; exact h2))
  obtain ⟨lieSubalgebraLieSpan, hElimInr_2⟩ : ∃ lieSubalgebraLieSpan : ℝ, lieSubalgebraLieSpan = intLogHeight ((elimInr_12 a₀ y m : ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : logInProof_23 - la ≤ lieSubalgebraLieSpan := by
    have h1 := logLeElimInr hLiouville_4 hy hu hcd
    have hLogEqLogLeLog_55 : logInProof_23 ≤ Real.log y := by rw [hLogInProof_9]; exact Real.log_le_log hH0 polynomialEval_20
    rw [hElimInr_2]
    rw [← hSubringIdentityNeValuation] at h1
    linarith
  clear hu
  obtain ⟨G, differentiableAtInProof_33⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (primeFactorsFilter_2 r i a₀ y m) := ⟨_, rfl⟩
  have hLogEqBy_338 : lm - la ≤ Real.log (natAbsPrimeFactors_4 a₀ y m) := by
    rw [hLogInProof_17, hSubringIdentityNeValuation]
    exact logBound_678 hLiouville_4 hm' hNeHm hmqImpl
  have subgroupInProof_125 : lm - la - (d - κ) * logInProof_23 + 3 / 2 * β * logInProof_23 ≤ G := by
    have h1 := hFG hT n r a₀ y m hr2Impl hnr (by omega) hm'
    rw [← hLogInProof_17, ← differentiableAtInProof_33] at h1
    linarith
  obtain ⟨hValueNonneg_24, hLamNonneg_3⟩ := lamNonneg_9 matrixCondition_92 hG hLogEqLogNonneg_48 hJdImpl hLamIdentity_17 hsdImpl hLamNeZero hla hLmNonneg hLogEqBy_347 hlu subgroupInProof_125
  obtain ⟨hSubMemIdeal_2, hLamNonneg_4⟩ := lamNonneg_6 hG hLogEqLogNonneg_48 hLhsIdentity hLiouville hJdImpl hLamIdentity_17 hsdImpl
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * logInProof_23 := le_mul_of_one_le_right (by linarith) hLogIdentity_170
  have hxJ : intLogHeight x ≤ J / 4 := by rw [extInProof_18]; linarith
  have hyJImpl : intLogHeight y ≤ J / 4 := by rw [extInProof_18]; linarith
  have hIsLocalRingEqIdeal : intLogHeight (optionEquivLeftEqAeval_2 F x y) ≤ J / 4 := by rw [hmdImpl, hLiouvilleIdentity_2]; exact hLiouville_5
  have hzJ : ∀ l, intLogHeight (elimElimInr r F x y l) ≤ J / 4 := bBound_23 hM hS hT hE hF.1 hValueNeZero_50 hy hxy hm hr2Impl hxJ hyJImpl hIsLocalRingEqIdeal
  have hOneLeCastIdentity_2 : intLogHeight (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.valueEqZero_125 (by norm_num)]
    linarith
  have hEvalEqBy_7 : ∀ j f, intLogHeight (eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [mvPolynomialInProof_185] using hzJ (Sum.inl 3)
      · simpa [mvPolynomialInProof_185] using hOneLeCastIdentity_2
    · simpa [mvPolynomialInProof_185] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [mvPolynomialInProof_185] using hzJ (Sum.inl 0)
      · simpa [mvPolynomialInProof_185] using hzJ (Sum.inl 1)
    · simpa [mvPolynomialInProof_185] using hOneLeCastIdentity_2
  obtain ⟨D, hD0, hDl, transcendentalZMod⟩ := hN F hF hValueNeZero_50
  have hM0Impl : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have hLiouville_6 : intLogHeight m ≤ J / 4 := by rw [hLiouvilleIdentity_2]; exact hLiouville_5
  have lamInProof_80 : intLogHeight (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.mulLeAdd_14 (x * y * m) D
    have h2 := Liouville.mulLeAdd_14 (x * y) m
    have h3 := Liouville.mulLeAdd_14 x y
    have hLiouville_2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
    have hkkImpl : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left hLiouville_2 hk0Impl.le
    have hLogEqBy_296 : intLogHeight D ≤ logInProof_23 := by
      rw [← hLogInProof_19] at hDl
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hk2Impl) hJ0Impl.le
    linarith
  have hRangeEqSumNonneg : ∑ f : ArithmeticRothCarrier_3 (r ^ 2 + 1), ((elimInProof_48 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (intLogHeight (eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) 0 f)) / J) = (K * lieSubalgebraLieSpan + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((elimInProof_48 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (intLogHeight (eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (primeFactorsFilter_2 r i a₀ y m)) := by
      intro i
      have hpos := evalPosInProof hM hS hF.1 hValueNeZero_50 hx hy hxy hm 0 (Sum.inr i)
      have logHeightLeFinrank : eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) 0 (Sum.inr i)) =
          (primeFactorsFilter_2 r i a₀ y m : ℤ) := by
        simp [mvPolynomialInProof_185, elimElimInr, ha₀, hmdImpl]
      rw [logHeightLeFinrank] at hpos ⊢
      have hValueEqZero_17 : (0 : ℝ) < ((primeFactorsFilter_2 r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.logIdentity_9 hpos.ne', Int.cast_natCast, abs_of_pos hValueEqZero_17]
      simp only [elimInProof_48, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (primeFactorsFilter_2 r i a₀ y m)),
      ← differentiableAtInProof_33]
    have h0 : eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (elimInr_12 a₀ y m : ℤ) := by
      simp [mvPolynomialInProof_185, elimElimInr, ha₀, hmdImpl]
    rw [h0, ← hElimInr_2]
    simp only [elimInProof_48, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have hInrMembership : ∑ f : ArithmeticRothCarrier_3 (r ^ 2 + 1), ((elimInProof_48 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (intLogHeight (eval (elimElimInr r F x y) (mvPolynomialInProof_185 (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (intLogHeight x / J) + ((3 * h : ℕ) : ℝ) * (intLogHeight y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [elimInProof_48, mvPolynomialInProof_185, elimElimInr]
  obtain ⟨τ, valuationInProof_91⟩ : ∃ τ : ArithmeticRothCarrier (r ^ 2 + 1) → ℝ, τ = fun l => intLogHeight (elimElimInr r F x y l) / J := ⟨_, rfl⟩
  have hMulEqDivMulCancel : ∀ l, τ l * J = intLogHeight (elimElimInr r F x y l) := fun l => by rw [valuationInProof_91, div_mul_cancel₀ _ hJ0Impl.ne']
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => by
    rw [valuationInProof_91]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJ0Impl.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := aevalCoeff_5
  obtain ⟨p, hp, hPDvdM, hkp, hvan⟩ := hC J (elimElimInr r F x y) (mvPolynomialInProof_121 F (r ^ 2 + 1)) (mvPolynomialInProof_185 (r ^ 2 + 1))
    (elimInProof_48 (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (arithmeticRoth_18 (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(hMulEqDivMulCancel l).ge, le_of_mul_le_mul_right (by rw [hMulEqDivMulCancel l]; linarith [hzJ l]) hJ0Impl⟩)
    (fun i => ⟨leTransMulNonneg_3 hF.1 hAddIdentity_47 hPowIdentity_400 hk2Impl hL1Impl (by rw [← hLogInProof_19]; linarith) i,
      evalEqZero_54 hM hS hT hE hF.1 hValueNeZero_50 hy hxy hm hr2Impl i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨keyMvPolynomial_6 hk1Impl hJ0Impl.le 0 f, ?_, evalPosInProof hM hS hF.1 hValueNeZero_50 hx hy hxy hm 0 f,
          hEvalEqBy_7 0 f⟩, pairwiseGtIsCoprime hS hT hE hxy hm hr2Impl 0, hValueNonneg_24, le_of_le_of_eq hLamNonneg_3 hRangeEqSumNonneg.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨keyMvPolynomial_6 hk1Impl hJ0Impl.le _ f, ?_, evalPosInProof hM hS hF.1 hValueNeZero_50 hx hy hxy hm _ f,
          hEvalEqBy_7 _ f⟩, pairwiseGtIsCoprime hS hT hE hxy hm hr2Impl _, hSubMemIdeal_2, le_of_le_of_eq hLamNonneg_4 hInrMembership.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    hM0Impl lamInProof_80
  have hLe_54 : ∀ l, τ l = intLogHeight (elimElimInr r F x y l) / J := fun l => by rw [valuationInProof_91]
  have hdivImpl : ∀ a c : ℝ, a ≤ c * logInProof_23 → a / J ≤ c * lam := fun a c h => by
    rw [hLamIdentity_17, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hJ0Impl.le
  have hslImpl : Real.log ((d : ℝ) + 2) ≤ s * logInProof_23 := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * linearMapFstAdd := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← hWLeD]
    linarith
  have hz0Impl : elimElimInr r F x y (Sum.inl 0) = x := rfl
  have hz1Impl : elimElimInr r F x y (Sum.inl 1) = y := rfl
  have hz2 : elimElimInr r F x y (Sum.inl 2) = m := hmdImpl
  have hInlEqBy : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [hLe_54, hz0Impl]
    exact hdivImpl _ _ (by linarith)
  have hYIdentity_3 : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [hLe_54, hz1Impl]
    exact hdivImpl _ _ (by linarith)
  have hInrIdentity_2 : τ (Sum.inl 2) ≤ lm / logInProof_23 * lam := by
    have h1 : lm / logInProof_23 * lam = lm / J := by
      rw [hLamIdentity_17]
      field_simp
    rw [hLe_54, hz2, hLiouvilleIdentity_2, h1]
  have hLogEqBy_229 : lm / logInProof_23 ≤ d * (1 + s) := by
    rw [div_le_iff₀ hLogEqLogNonneg_48]
    linarith
  obtain ⟨P, hP, hPNeBot⟩ := transcendentalZMod x y hx hy hxy hm p hp hkp (by rw [hmdImpl]; exact hPDvdM) lam s (lm / logInProof_23) τ hLamNonneg_2 hs0 (div_nonneg hLmNonneg hLogEqLogNonneg_48.le)
    hLogEqBy_229 inlInProof_57 hInlEqBy hYIdentity_3 hInrIdentity_2
  exact hPNeBot (hvan P hP)

end Arithmetic.Roth
