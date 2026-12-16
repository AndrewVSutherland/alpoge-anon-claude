module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.BumpProfiles.ErrHq
public import P.GaloisPrimeEstimates.BumpProfiles.IsAlgebraicInlIdentityConditionMono
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableNNRealHbase

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

private theorem addBound_188 {Ls : ℝ} (hL : 0 ≤ Ls) : (negOneSmul Ls : ℝ) ≤ 4 * Ls + 1 := by
  unfold negOneSmul
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * Ls by linarith)
  linarith

private theorem mulBoundInProof_108 {Ls : ℝ} : 4 * Ls ≤ negOneSmul Ls := Nat.le_ceil _

private theorem unfoldOneLeIffNeZeroLe {Ls : ℝ} (hL : 100 ≤ Ls) : 3 ≤ hbaseInProof Ls := by
  unfold hbaseInProof negOneSmul
  have : 1 ≤ ⌈4 * Ls⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem powBoundInProof_259 {Ls : ℝ} (hL : 100 ≤ Ls) : (hbaseInProof Ls : ℝ) ≤ Ls ^ 2 := by
  unfold hbaseInProof
  push_cast
  have := addBound_188 (show 0 ≤ Ls by linarith)
  nlinarith

private theorem powLeMax_8 {Ls : ℝ} (hL : 100 ≤ Ls) {c₀ continuousGtFderiv : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * Ls + 1) :
    Ls ^ c₀ + (2 * N + 1) * (360 * Ls + 2 + Ls ^ continuousGtFderiv) ≤ Ls ^ (max c₀ continuousGtFderiv + 5) ∧
      Ls ^ c₀ + (12 * N + 2) ≤ Ls ^ (max c₀ continuousGtFderiv + 5) := by
  have hL1Impl : (1 : ℝ) ≤ Ls := by linarith
  set M := max c₀ continuousGtFderiv
  set A := Ls ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ hL1Impl
  have locInProof_63 : Ls ≤ A := by
    calc Ls = Ls ^ 1 := (pow_one Ls).symm
      _ ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hPowEqPowLePowRight_43 : Ls ^ 2 ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hPowEqPowLePowRight_33 : Ls ^ c₀ ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hPowEqPowLePowRight_29 : Ls ^ continuousGtFderiv ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hPowEqBy_54 : Ls * Ls ^ continuousGtFderiv ≤ A := by
    calc Ls * Ls ^ continuousGtFderiv = Ls ^ (continuousGtFderiv + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ hL1Impl (by omega)
  have hL3 : (10 : ℝ) ^ 6 ≤ Ls ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Ls ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : Ls ^ (M + 5) = A * Ls ^ 3 := by rw [hA, ← pow_add]
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hDNonneg : (0 : ℝ) ≤ Ls ^ continuousGtFderiv := by positivity
  have hbrImpl : (0 : ℝ) ≤ 360 * Ls + 2 + Ls ^ continuousGtFderiv := by positivity
  have h1 : (2 * N + 1) * (360 * Ls + 2 + Ls ^ continuousGtFderiv) ≤ (8 * Ls + 3) * (360 * Ls + 2 + Ls ^ continuousGtFderiv) :=
    mul_le_mul_of_nonneg_right (by linarith) hbrImpl
  have hPowIdentity_82 : 4000 * A ≤ A * Ls ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem logLePrimes (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G Ls l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ Ls → 100 ≤ Ls → Real.log S ≤ Ls → (∀ P ∈ ω.S, Real.log P ≤ Ls) →
    Ls ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * Ls →
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => e₀ (μ / l)) β (fun _ => b ^ 6)
      (l * Ls ^ c₀) (Ls ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => measurableNNRealHbase Ls e₀ (μ / l)) β
        (fun _ => q) (l * (∫ x, (measurableNNRealHbase Ls e₀ x : ℝ)) * Real.log q + l * Ls ^ c) (Ls ^ c / S) := by
  obtain ⟨continuousGtFderiv, hD⟩ := MvPolynomialReflMoveIntegerCases.sqrtIdentity L
  refine ⟨max c₀ continuousGtFderiv + 5, ?_⟩
  intro w ω β S G Ls l b _ e₀ hreg hAlgebraMapLeT hL hBallMembership hLogLeS hLc hl hPowLeG_3 hValueNonneg_30 hem he1 hex uniformPoints hStepEqLeISup hbL hbase q _ elimSym_2 hbq hq
  set c := max c₀ continuousGtFderiv + 5 with hc
  have hL1Impl : (1 : ℝ) ≤ Ls := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have mvPolynomialInProof_11 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hPowEqLeSelfPow_25 : Ls ≤ Ls ^ c := le_self_pow₀ hL1Impl (by omega)
  have hPowEqLeTrans_43 : Ls ^ continuousGtFderiv ≤ S := le_trans (pow_le_pow_right₀ hL1Impl (by omega)) (hLc.trans mvPolynomialInProof_11)
  have hLogIdentity_30 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [hLogLeS P hP]
  have hs : MvPolynomialReflMoveIntegerCases.UltrafilterTendstoTendstoCharZero w ω S G Ls l b continuousGtFderiv (hbaseInProof Ls) :=
    { reg := hreg, hAlgebraMapBound_5 := hAlgebraMapLeT, subgroupInProof_7 := unfoldOneLeIffNeZeroLe hL, hPowBound_18 := powBoundInProof_259 hL, hLe_26 := hL, sublatticeSub_2 := hBallMembership,
      hLogBound_15 := hLogLeS, hPowLeS_3 := hPowEqLeTrans_43, hPowLeL := hl, hPowLeG := hPowLeG_3, memOfValuationLeOne := hValueNonneg_30, hPowLeB := hStepEqLeISup, bL := hbL, step := hD,
      shrink := MvPolynomialReflMoveIntegerCases.errHq hreg hLogIdentity_30 }
  clear hD
  have he₀ : MvPolynomialReflMoveIntegerCases.MeasurableIccCondition l e₀ := ⟨hem, he1, hex, uniformPoints⟩
  have hAlgebraMapNeZero := hs.lPos
  have hLogNonposIdentity := hs.oneLeLog_5
  have hVAddEqB : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : MvPolynomialReflMoveIntegerCases.IsAlgebraicInlIdentityCondition w ω S l e₀ β (b ^ 6) (l * Ls ^ c₀) (Ls ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [MvPolynomialReflMoveIntegerCases.valueNonneg_46 hAlgebraMapNeZero.le e₀, Real.log_nonneg hVAddEqB], le_rfl⟩
  set N := negOneSmul Ls with hXIdentity_2
  have hNlt : (N : ℝ) ≤ 4 * Ls + 1 := addBound_188 (by linarith)
  have extInProof_11 : 4 * Ls ≤ N := mulBoundInProof_108
  have idealMembershipAddBound : S ^ (1 / 4 : ℝ) ≤ Real.exp (Ls / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have coreInProof_93 : Real.exp (Ls / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have hpowN : (0 : ℝ) < 2 ^ N := by positivity
  have hLogBound_45 : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨aevalEqEvalEval, hPolynomialMvPolynomial⟩ := powLeMax_8 hL (c₀ := c₀) (continuousGtFderiv := continuousGtFderiv) hNlt
  have hSIdentity_2 : 180 * Ls ≤ Ls ^ c := by
    have lamInProof_81 : Ls ^ 3 ≤ Ls ^ c := pow_le_pow_right₀ hL1Impl (by omega)
    have h2 : 180 ≤ Ls * Ls := by nlinarith
    have : 180 * Ls ≤ Ls ^ 3 := by
      calc 180 * Ls ≤ (Ls * Ls) * Ls := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = Ls ^ 3 := by ring
    linarith
  have hLogLePow_17 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hU : hs.U = l * (360 * Ls + 2 + Ls ^ continuousGtFderiv) := rfl
  have eqnsInProof_3 : 2 * l * S ^ (1 / 4 : ℝ) + (l * Ls ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * Ls ^ c₀ + (2 * N + 1) * (l * (360 * Ls + 2 + Ls ^ continuousGtFderiv)) =
        l * (Ls ^ c₀ + (2 * N + 1) * (360 * Ls + 2 + Ls ^ continuousGtFderiv)) := by ring
    rw [this]
    have hLeTransIdentity_19 : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
    have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
    have hDivEqMulInvIdentity : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
      have toIntegerInProof := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hLeTransIdentity_19 3
      have e4 : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
      calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
        _ = S := by rw [← e4, ← hSt]
    nlinarith [mul_le_mul_of_nonneg_left aevalEqEvalEval hAlgebraMapNeZero.le, mul_le_mul_of_nonneg_left hLc hAlgebraMapNeZero.le]
  have hExpBound_9 : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have hValuationSubringEqMul : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hEImpl : Ls ^ c₀ / S + (12 * N + 2) / S ≤ Ls ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hPolynomialMvPolynomial hS0.le
  have hEb : Ls ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine hEImpl.trans ?_
    rw [div_le_iff₀ hS0, hExpBound_9]
    exact hLc.trans hValuationSubringEqMul
  have hE1 : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, hErrBound⟩ := hs.pairIdentity_3 he₀ h0 q hbq hq hLogBound_45 hLogLePow_17 mvPolynomialInProof_11 eqnsInProof_3 hEb hE1
  refine MvPolynomialReflMoveIntegerCases.monoInProof w hH ?_ (hErrBound.trans hEImpl)
  rw [hU] at hB
  unfold MvPolynomialReflMoveIntegerCases.errInProof_2 at hB
  have : l * Ls ^ c₀ + (2 * N + 1) * (l * (360 * Ls + 2 + Ls ^ continuousGtFderiv)) ≤ l * Ls ^ c := by
    have e1 : l * Ls ^ c₀ + (2 * N + 1) * (l * (360 * Ls + 2 + Ls ^ continuousGtFderiv)) =
        l * (Ls ^ c₀ + (2 * N + 1) * (360 * Ls + 2 + Ls ^ continuousGtFderiv)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left aevalEqEvalEval hAlgebraMapNeZero.le
  have e2 : l * (∫ x, (measurableNNRealHbase Ls e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((measurableNNReal (hbaseInProof Ls))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
