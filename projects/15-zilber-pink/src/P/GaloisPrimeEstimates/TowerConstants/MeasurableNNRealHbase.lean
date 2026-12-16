module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.BumpProfiles.ErrHq2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def negOneSmul (L : ℝ) : ℕ := ⌈4 * L⌉₊

def hbaseInProof (L : ℝ) : ℕ := 20 * negOneSmul L

def measurableNNRealHbase (L : ℝ) (e₀ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (measurableNNReal (hbaseInProof L))^[negOneSmul L] e₀

private theorem addBound_188 {L : ℝ} (hL : 0 ≤ L) : (negOneSmul L : ℝ) ≤ 4 * L + 1 := by
  unfold negOneSmul
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * L by linarith)
  linarith

private theorem mulBoundInProof_108 {L : ℝ} : 4 * L ≤ negOneSmul L := Nat.le_ceil _

private theorem unfoldOneLeIffNeZeroLe {L : ℝ} (hL : 100 ≤ L) : 3 ≤ hbaseInProof L := by
  unfold hbaseInProof negOneSmul
  have : 1 ≤ ⌈4 * L⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem powBoundInProof_259 {L : ℝ} (hL : 100 ≤ L) : (hbaseInProof L : ℝ) ≤ L ^ 2 := by
  unfold hbaseInProof
  push_cast
  have := addBound_188 (show 0 ≤ L by linarith)
  nlinarith

private theorem powLeMax_8 {L : ℝ} (hL : 100 ≤ L) {c₀ continuousGtFderiv : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * L + 1) :
    L ^ c₀ + (2 * N + 1) * (360 * L + 2 + L ^ continuousGtFderiv) ≤ L ^ (max c₀ continuousGtFderiv + 5) ∧
      L ^ c₀ + (12 * N + 2) ≤ L ^ (max c₀ continuousGtFderiv + 5) := by
  have hL1Impl : (1 : ℝ) ≤ L := by linarith
  set M := max c₀ continuousGtFderiv
  set A := L ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ hL1Impl
  have locInProof_63 : L ≤ A := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hPowEqPowLePowRight_43 : L ^ 2 ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hPowEqPowLePowRight_33 : L ^ c₀ ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hPowEqPowLePowRight_29 : L ^ continuousGtFderiv ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hPowEqBy_54 : L * L ^ continuousGtFderiv ≤ A := by
    calc L * L ^ continuousGtFderiv = L ^ (continuousGtFderiv + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hL3 : (10 : ℝ) ^ 6 ≤ L ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : L ^ (M + 5) = A * L ^ 3 := by rw [hA, ← pow_add]
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hDNonneg : (0 : ℝ) ≤ L ^ continuousGtFderiv := by positivity
  have hbrImpl : (0 : ℝ) ≤ 360 * L + 2 + L ^ continuousGtFderiv := by positivity
  have h1 : (2 * N + 1) * (360 * L + 2 + L ^ continuousGtFderiv) ≤ (8 * L + 3) * (360 * L + 2 + L ^ continuousGtFderiv) :=
    mul_le_mul_of_nonneg_right (by linarith) hbrImpl
  have hPowIdentity_82 : 4000 * A ≤ A * L ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem logLePrimes (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    UltrafilterFilterAtTopUniformOnData ω S G → 100 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => e₀ (μ / l)) (fun _ => b ^ 6)
      (l * L ^ c₀) (L ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => measurableNNRealHbase L e₀ (μ / l)) (fun _ => q)
        (l * (∫ x, (measurableNNRealHbase L e₀ x : ℝ)) * Real.log q + l * L ^ c) (L ^ c / S) := by
  obtain ⟨continuousGtFderiv, hD⟩ := MvPolynomialReflMoveIntegerCases.sqrtIdentity
  refine ⟨max c₀ continuousGtFderiv + 5, ?_⟩
  intro w ω S G L l b _ e₀ hreg hL hBallMembership hLogLeS hLc hl hPowLeG_3 hValueNonneg_30 hem he1 hex uniformPoints hStepEqLeISup hbL hbase q _ elimSym_2 hbq hq
  set c := max c₀ continuousGtFderiv + 5 with hc
  have hL1Impl : (1 : ℝ) ≤ L := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have mvPolynomialInProof_11 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hPowEqLeSelfPow_25 : L ≤ L ^ c := le_self_pow₀ hL1Impl (by omega)
  have hPowEqLeTrans_43 : L ^ continuousGtFderiv ≤ S := le_trans (pow_le_pow_right₀ hL1Impl (by omega)) (hLc.trans mvPolynomialInProof_11)
  have hLogIdentity_30 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [hLogLeS P hP]
  have hs : MvPolynomialReflMoveIntegerCases.UltrafilterTendstoTendstoCharZero w ω S G L l b continuousGtFderiv (hbaseInProof L) :=
    { reg := hreg, subgroupInProof_7 := unfoldOneLeIffNeZeroLe hL, hPowBound_18 := powBoundInProof_259 hL, hLe_26 := hL, sublatticeSub_2 := hBallMembership,
      hLogBound_15 := hLogLeS, hPowLeS_3 := hPowEqLeTrans_43, hPowLeL := hl, hPowLeG := hPowLeG_3, memOfValuationLeOne := hValueNonneg_30, hPowLeB := hStepEqLeISup, bL := hbL, step := hD,
      shrink := MvPolynomialReflMoveIntegerCases.errHq hreg hLogIdentity_30 }
  clear hD
  have he₀ : MvPolynomialReflMoveIntegerCases.MeasurableIccCondition l e₀ := ⟨hem, he1, hex, uniformPoints⟩
  have hAlgebraMapNeZero := hs.lPos
  have hLogNonposIdentity := hs.oneLeLog_5
  have hVAddEqB : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : MvPolynomialReflMoveIntegerCases.IsAlgebraicInlIdentityCondition w ω S l e₀ (b ^ 6) (l * L ^ c₀) (L ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [MvPolynomialReflMoveIntegerCases.valueNonneg_46 hAlgebraMapNeZero.le e₀, Real.log_nonneg hVAddEqB], le_rfl⟩
  set N := negOneSmul L with hXIdentity_2
  have hNlt : (N : ℝ) ≤ 4 * L + 1 := addBound_188 (by linarith)
  have extInProof_11 : 4 * L ≤ N := mulBoundInProof_108
  have idealMembershipAddBound : S ^ (1 / 4 : ℝ) ≤ Real.exp (L / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have coreInProof_93 : Real.exp (L / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have hpowN : (0 : ℝ) < 2 ^ N := by positivity
  have hLogBound_45 : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨aevalEqEvalEval, hPolynomialMvPolynomial⟩ := powLeMax_8 hL (c₀ := c₀) (continuousGtFderiv := continuousGtFderiv) hNlt
  have hSIdentity_2 : 180 * L ≤ L ^ c := by
    have lamInProof_81 : L ^ 3 ≤ L ^ c := pow_le_pow_right₀ hL1Impl (by omega)
    have h2 : 180 ≤ L * L := by nlinarith
    have : 180 * L ≤ L ^ 3 := by
      calc 180 * L ≤ (L * L) * L := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = L ^ 3 := by ring
    linarith
  have hLogLePow_17 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hLeTransIdentity_19 : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
  have hDivEqMulInvIdentity : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
    have toIntegerInProof := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hLeTransIdentity_19 3
    have e4 : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
    calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
      _ = S := by rw [← e4, ← hSt]
  have hU : hs.U = l * (360 * L + 2 + L ^ continuousGtFderiv) := rfl
  have eqnsInProof_3 : 2 * l * S ^ (1 / 4 : ℝ) + (l * L ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * L ^ c₀ + (2 * N + 1) * (l * (360 * L + 2 + L ^ continuousGtFderiv)) =
        l * (L ^ c₀ + (2 * N + 1) * (360 * L + 2 + L ^ continuousGtFderiv)) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left aevalEqEvalEval hAlgebraMapNeZero.le, mul_le_mul_of_nonneg_left hLc hAlgebraMapNeZero.le]
  have hExpBound_9 : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have hValuationSubringEqMul : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hEImpl : L ^ c₀ / S + (12 * N + 2) / S ≤ L ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hPolynomialMvPolynomial hS0.le
  have hEb : L ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine hEImpl.trans ?_
    rw [div_le_iff₀ hS0, hExpBound_9]
    exact hLc.trans hValuationSubringEqMul
  have hE1 : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, hErrBound⟩ := hs.pairIdentity_3 he₀ h0 q hbq hq hLogBound_45 hLogLePow_17 mvPolynomialInProof_11 eqnsInProof_3 hEb hE1
  refine MvPolynomialReflMoveIntegerCases.monoInProof w hH ?_ (hErrBound.trans hEImpl)
  rw [hU] at hB
  unfold MvPolynomialReflMoveIntegerCases.errInProof_2 at hB
  have : l * L ^ c₀ + (2 * N + 1) * (l * (360 * L + 2 + L ^ continuousGtFderiv)) ≤ l * L ^ c := by
    have e1 : l * L ^ c₀ + (2 * N + 1) * (l * (360 * L + 2 + L ^ continuousGtFderiv)) =
        l * (L ^ c₀ + (2 * N + 1) * (360 * L + 2 + L ^ continuousGtFderiv)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left aevalEqEvalEval hAlgebraMapNeZero.le
  have e2 : l * (∫ x, (measurableNNRealHbase L e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((measurableNNReal (hbaseInProof L))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end ZeroFreeHalfPlane
