module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem valueNonneg_13 (sc : UltrafilterTendstoAtTopRepData) (k : ℕ) : 0 ≤ ResidueFamilyEstimates.oneInProof sc k := by
  unfold ResidueFamilyEstimates.oneInProof
  exact Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _

theorem unfoldRpowLeRpowOfExponentLeLe (sc : UltrafilterTendstoAtTopRepData) : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  unfold ResidueFamilyEstimates.oneInProof
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)

theorem powBoundInProof_883 (sc : UltrafilterTendstoAtTopRepData) : sc.T ^ (1 / 2000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  unfold ResidueFamilyEstimates.oneInProof
  rw [← Real.rpow_add hT0Impl, ← Real.rpow_mul_natCast hT0Impl.le]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem leTransPowLePowRightLe_4 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {τ hh : ℝ} (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-2 : ℝ))
    (listHeightLog : 0 ≤ hh) (hhT : hh ≤ sc.T) : toFunToLex τ hh ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have hPowEqPowSucc_6 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
      _ = sc.T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul hT0Impl.le]; norm_num
  have h2 : τ * hh ≤ sc.T ^ (-2 : ℝ) * sc.T := mul_le_mul hτ hhT listHeightLog (by positivity)
  have h3 : sc.T ^ (-2 : ℝ) * sc.T = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one hT0Impl.ne']; norm_num
  have h4 : sc.T ^ (-(3 : ℝ) / 2) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have expInProof_148 : (4 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hPowEqPowSucc_6 (by norm_num)
    have e : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5 : 4 * sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(1 : ℝ) / 2) := by
    have e : sc.T ^ (-(1 : ℝ) / 2) = sc.T ^ (1 / 2 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right expInProof_148 (by positivity)
  have h6Impl : sc.T ^ (-(1 : ℝ) / 2) ≤ ResidueFamilyEstimates.oneInProof sc 5 ^ 2 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_mul_natCast hT0Impl.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h7 : 3 * τ ^ ((3 : ℝ) / 4) + τ * hh ≤ ResidueFamilyEstimates.oneInProof sc 5 ^ 2 := by linarith
  unfold toFunToLex
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * hh) ≤ Real.sqrt (ResidueFamilyEstimates.oneInProof sc 5 ^ 2) := Real.sqrt_le_sqrt h7
    _ = ResidueFamilyEstimates.oneInProof sc 5 := Real.sqrt_sq (valueNonneg_13 sc 5)

theorem powBoundInProof_1416 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 2000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 2000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h2 : Θ ^ (2000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4]; norm_num
      _ ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

theorem valuationLeOne_9 {c : ℕ} (hc : 2000 ≤ c) {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀)
    (hR : ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0) :
    (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one coefficientNormInProof
  have hr : (2 * r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have hβ := hN.hValuePos
    have hβ' := hN.hLe_12
    have relIndexInProof_2 : 60 * (r : ℝ) / β ≤ artinLSeriesCutOutInWeight β r := Nat.le_ceil _
    have : 2 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; nlinarith
    linarith
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hΘ : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := powBoundInProof_1416 coefficientNormInProof hc hR.env.hPowBound_10
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have e : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) = (10 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h10Impl : (2 : ℝ) ≤ (10 : ℝ) ^ (5 / 2 : ℝ) :=
      le_trans (by norm_num) (Real.self_le_rpow_of_one_le (by norm_num) (by norm_num))
    linarith
  clear hT
  have e : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have hLeTransIdentity_8 := hR.realInProof_8
  have ht0Impl : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
  rw [hρ, e]
  nlinarith

theorem xLeSqrt {x CardBoxCondition T M : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : x ^ 2 ≤ CardBoxCondition * T ^ (1 / 1000 : ℝ) * M) :
    x ≤ Real.sqrt |CardBoxCondition| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
  have e : Real.sqrt (T ^ (1 / 1000 : ℝ)) = T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]; norm_num
  have h' : x ^ 2 ≤ |CardBoxCondition| * T ^ (1 / 1000 : ℝ) * M :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hM)
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (|CardBoxCondition| * T ^ (1 / 1000 : ℝ) * M) := Real.sqrt_le_sqrt h'
    _ = Real.sqrt |CardBoxCondition| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _), e]

theorem sqrtBound_3 {A P S evalTaylor_4 δ ε t e5 e6 M CardBoxCondition sublatticeSub subringConditionYPairCondition : ℝ}
    (hcone : A ^ 2 - A * δ - P * ε ≤ evalTaylor_4) (hS : S ^ 2 ≤ A ^ 2 + subringConditionYPairCondition * e6 ^ 2 * M)
    (hA0Impl : 0 ≤ A) (hA : A ≤ Real.sqrt |CardBoxCondition| * t * Real.sqrt M) (hP0 : 0 ≤ P)
    (hP : P ≤ 3 * (Real.sqrt |CardBoxCondition| * t * Real.sqrt M)) (hValueNonneg : 0 ≤ δ) (hδ : δ ≤ 2 * e5 * Real.sqrt M + 12 * e5)
    (hε0 : 0 ≤ ε) (hε : ε ≤ |sublatticeSub| * e5 * Real.sqrt M) (ht0Impl : 0 ≤ t) (hExpIdentity_6 : 0 ≤ e5) (hte : t * e5 ≤ e6 ^ 2)
    (hM0Impl : 0 ≤ M) (hMs : Real.sqrt M ≤ M) :
    S ^ 2 - (|subringConditionYPairCondition| + 14 * Real.sqrt |CardBoxCondition| + 3 * Real.sqrt |CardBoxCondition| * |sublatticeSub|) * e6 ^ 2 * M ≤ evalTaylor_4 := by
  set q := Real.sqrt |CardBoxCondition| with hq
  set m := Real.sqrt M with hm
  have hq0Impl : 0 ≤ q := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = M := Real.mul_self_sqrt hM0Impl
  have hFinrankEqMulLeMulOfNonnegLeft : A * δ ≤ 14 * q * e6 ^ 2 * M := by
    have s1 : A * δ ≤ (q * t * m) * (2 * e5 * m + 12 * e5) :=
      mul_le_mul hA hδ hValueNonneg (by positivity)
    have s2 : (q * t * m) * (2 * e5 * m + 12 * e5) = q * (t * e5) * (2 * (m * m) + 12 * m) := by ring
    have s3Impl : 2 * (m * m) + 12 * m ≤ 14 * M := by rw [hmm]; linarith
    have s4Impl : q * (t * e5) * (2 * (m * m) + 12 * m) ≤ q * (t * e5) * (14 * M) :=
      mul_le_mul_of_nonneg_left s3Impl (by positivity)
    have cardGt : q * (t * e5) * (14 * M) ≤ q * e6 ^ 2 * (14 * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte hq0Impl) (by positivity)
    nlinarith
  have hPε : P * ε ≤ 3 * q * |sublatticeSub| * e6 ^ 2 * M := by
    have s1 : P * ε ≤ (3 * (q * t * m)) * (|sublatticeSub| * e5 * m) := mul_le_mul hP hε hε0 (by positivity)
    have s2 : (3 * (q * t * m)) * (|sublatticeSub| * e5 * m) = 3 * q * |sublatticeSub| * (t * e5) * (m * m) := by ring
    have s3Impl : 3 * q * |sublatticeSub| * (t * e5) * (m * m) ≤ 3 * q * |sublatticeSub| * e6 ^ 2 * (m * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte (by positivity)) (by positivity)
    rw [hmm] at s2 s3Impl
    linarith
  have hCNImpl : subringConditionYPairCondition * e6 ^ 2 * M ≤ |subringConditionYPairCondition| * e6 ^ 2 * M := by
    have : 0 ≤ e6 ^ 2 * M := by positivity
    nlinarith [le_abs_self subringConditionYPairCondition]
  nlinarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2
