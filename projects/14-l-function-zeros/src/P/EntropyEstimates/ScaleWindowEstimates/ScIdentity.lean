module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
public import P.EntropyEstimates.ScaleWindowEstimates.LogbRpowLogb
public import P.EntropyEstimates.ScaleWindowEstimates.LogLeFloor
public import P.EntropyEstimates.ScaleWindowEstimates.IndicatorIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter.IocDisjointIocIndicatorUnionOfTheory

theorem scIdentity_5 (hH : NeZeroMeasurableConditionCondition) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ qInProof : ℝ, 1 ≤ qInProof → Real.log qInProof ≤ Θ ^ 2 →
    ∃ (sc' : UltrafilterTendstoAtTopRepData) (g' : TendstoFinsetSumCondition) (k : Fin (m + 1) → ℕ),
      padicAlgCl c' sc' g' ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      4 * qInProof * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n ∧ g'.β = 10 * ϖ ∧
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) ∧ Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) ∧
      (∀ i, sc'.n ≤ k i) ∧ UnivFilterCondition_2 ((g'.β * sc'.T) ^ c') (fun i => 2 ^ k i) ∧
      (∀ i, qInProof * (g'.β * sc'.T) ^ c' ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c' * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.tendstoGtElimDistinct j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) ∧
      Nonempty (∀ i, w.AtTopMeasureCondition sc' (2 ^ k i) (ZeroFreeHalfPlane.Cone.coneInProof_2 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)))) := by
  obtain ⟨cF, hF⟩ := ZeroFreeHalfPlane.existsNeZeroMeasurableCondition_2 hH
  refine ⟨0, 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)), ?_⟩
  have hX1 : (c' + 22) * cF ≤ (c' + 22) * (cF + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hX2 : c' + 22 ≤ (c' + 22) * (cF + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hCBound_2 : 1000 * (2 * (3 + cF + 5 * c') + 3) ≤
      1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := Nat.le_add_right _ _
  have hcF : (c' + 21 + 1) * cF ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    have : (c' + 21 + 1) * cF = (c' + 22) * cF := rfl
    omega
  have hAddEqBy_142 : 40 * (c' + 22) ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    omega
  generalize 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) = c at hCBound_2 hcF hAddEqBy_142 ⊢
  have hSmallIdentity_6 : (c' + 20 + 1) * 20 ≤ c := by linarith only [hAddEqBy_142]
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS qInProof hR1 integerInProof_27
  obtain ⟨⟨⟨he, hArithmeticActionMemSubmodule⟩, -, expInProof_150, hPowBound_72, hlo, hΛ, hSubringMembershipIdentity, consValFinOne, hOneIdentity_12⟩, hbig, invAnti, hEnvIdentity⟩ := hE
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTBound_2
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hLe_50 : 100 ≤ Θ := hS.leTransLe
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith only [hLe_50]
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hLeTransIdentity_39 : 100 ≤ g.β :=
    calc (100 : ℝ) ≤ sc.T := hTBound_2
      _ ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
      _ ≤ g.β := hPowBound_72
  have hP1 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hT0Impl.le (by linarith only [hLeTransIdentity_39])
  have hP0 : 0 < g.β * sc.T := mul_pos filterInProof_54 hT0Impl
  obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := (sc.existsComputableEffectiveCase p hp).1.trans (sc.existsComputableEffectiveCase p hp).2
  have hOneLeLo : 1 ≤ sc.lo := (one_le_pow₀ (coefficientNormInProof.trans hP1)).trans hlo
  have hHahnSeriesIdentity : 1 ≤ sc.Y := hOneLeLo.trans hLtOfMulLtMulLeft
  have hLogEqLogNonneg_12 : 0 ≤ Real.log sc.Y := Real.log_nonneg hHahnSeriesIdentity
  have hLogBound_41 : Real.log sc.Y ≤ Θ := hS.hLogBound_13
  have hLogEqLogNonneg_15 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg (coefficientNormInProof.trans hP1)
  have hAlgebraMapLeT : (c : ℝ) * Real.log (g.β * sc.T) ≤ Θ := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (pow_pos hP0 c) (hlo.trans hLtOfMulLtMulLeft)).trans hLogBound_41
  have hcR : (40 : ℝ) * ((c' : ℝ) + 22) ≤ c := by exact_mod_cast hAddEqBy_142
  have hLogEqMulLeMulOfNonnegLeft : ((c' : ℝ) + 22) * Real.log (g.β * sc.T) ≤ Θ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hcR, (Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) hLogEqLogNonneg_15).trans hAlgebraMapLeT
  have hLogBound_37 : Real.log sc.T ≤ Real.log (g.β * sc.T) := Real.log_le_log hT0Impl hP1
  have hLogEqBy_337 : 20 * Real.log sc.T ≤ Θ := by
    have : 20 * Real.log (g.β * sc.T) ≤ ((c' : ℝ) + 22) * Real.log (g.β * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith only [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) hLogEqLogNonneg_15
    linarith only [this, hLogBound_37, hLogEqMulLeMulOfNonnegLeft]
  have hi₀ : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ hMap).trans hS.hAddBound_4
  have hValueNonneg_21 := g.hValuePos_2
  have hWithZeroIdentity : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hExpEqAddOneLeExp_2 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi₀ hValueNonneg_21.le)).trans expInProof_150
  set β' : ℝ := 10 * (ϖ : ℝ) with hβ'
  have hExpIdentity_110 : β' = 4 * (g.β * Real.exp (i₀ * g.η)) := by rw [hβ', hS.hExpIdentity]; ring
  have hMulIdentity_386 : 4 * g.β ≤ β' := by rw [hExpIdentity_110]; nlinarith only [hWithZeroIdentity, filterInProof_54]
  have hMulIdentity_316 : β' ≤ 4 * g.β * sc.T := by rw [hExpIdentity_110]; nlinarith only [hExpEqAddOneLeExp_2, filterInProof_54]
  have hValueNeZero_48 : 0 < β' := by linarith only [hMulIdentity_386, filterInProof_54]
  have hInvAntiIdentity_4 : β'⁻¹ ≤ sc.τ := (inv_anti₀ filterInProof_54 (by linarith only [hMulIdentity_386, filterInProof_54])).trans hArithmeticActionMemSubmodule
  let g' : TendstoFinsetSumCondition := logLeFloor β' sc.T hValueNeZero_48 hTBound_2
  have hExpEqMul : Real.exp (g'.K * g'.η) = 2 * (1 - 2 / sc.T) := expEqMul β' sc.T hValueNeZero_48 hTBound_2
  have hProd : (g'.K : ℝ) ≤ sc.T := Nat.floor_le hT0Impl.le
  have hPowEqLeTrans_3 : 0 < 2 / sc.T := div_pos two_pos hT0Impl
  have hExpIdentity_107 : Real.exp (g'.K * g'.η) ≤ sc.T := by rw [hExpEqMul]; linarith only [hPowEqLeTrans_3, hTBound_2]
  have hR0Impl : 0 < qInProof := by linarith only [hR1]
  have hX : 1 ≤ 4 * qInProof * sc.T ^ 20 := by
    have : 1 ≤ sc.T ^ 20 := one_le_pow₀ coefficientNormInProof
    nlinarith only [this, hR1]
  set n' := indicatorIdentity_2 (4 * qInProof * sc.T ^ 20) with hPInProof_8
  have hAddEqSubAddCancel : 1 ≤ n' := oneLeIndicatorIdentity _
  have hsq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hLe_50 hFrameIdentity_4; linarith only [this]
  have hn0Impl : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hn' : (n' : ℝ) ≤ 2 * Θ ^ 2 := by
    have h := Real.log_le_log (by positivity) (indicatorIdentityLeMul hX)
    rw [Real.log_pow, show 4 * (4 * qInProof * sc.T ^ 20) = 2 ^ 4 * qInProof * sc.T ^ 20 by ring,
      Real.log_mul (mul_pos (by norm_num) hR0Impl).ne' (pow_pos hT0Impl 20).ne',
      Real.log_mul (by norm_num) hR0Impl.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    have hl2Impl := Real.log_two_gt_d9
    have hLogEqLogNonneg := Real.log_two_lt_d9
    have h1 : (n' : ℝ) * 0.69 ≤ n' * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [hl2Impl]) hn0Impl
    linarith only [h, h1, hLogEqLogNonneg, integerInProof_27, hLogEqBy_337, hsq, hLe_50]
  have hB := sqrtLeAdd (M := 3 + cF + 5 * c') (by linarith only [hLe_50] : (2 : ℝ) ≤ Θ) hCBound_2 hS.hPowBound_7
  push_cast at hB
  have hLogEqMulNonneg_12 : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
  have hValueNonneg_36 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have hPowEqPowNonneg_7 : 0 ≤ Θ ^ 3 := pow_nonneg hFrameIdentity_4 3
  have hPowEqBy_358 : 2 * Θ ^ 3 ≤ 2 * ((3 : ℝ) + cF + 5 * c') * Θ ^ 3 := by
    linarith only [mul_nonneg hLogEqMulNonneg_12 hPowEqPowNonneg_7, mul_nonneg hValueNonneg_36 hPowEqPowNonneg_7, hPowEqPowNonneg_7]
  have hTT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hLogEqBy_307 : (n' : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (n' : ℝ) * Real.log sc.Y ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hn' hLogBound_41 hLogEqLogNonneg_12 (by positivity)
    linarith only [this, hPowEqBy_358, hB]
  have hPowEqPowPos_33 : 0 < sc.T ^ (c' + 20) := pow_pos hT0Impl _
  have hPowEqPowLePowRight_210 : sc.T ^ (c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hHouseEqBy_3 : (sc.T ^ (c' + 20))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by omega))
  have hτ_le : sc.τ ≤ ((sc.T ^ (c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le)
      (div_le_div_of_nonneg_right (he.trans (inv_anti₀ hPowEqPowPos_33 hPowEqPowLePowRight_210)) hT0Impl.le) 4)
  have hG1Impl : 1 ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have hG0Impl : 0 < sc.G := by linarith only [hG1Impl]
  have hMaxEqBy_14 : (sc.G / (sc.T ^ (c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (c' + 20)) ^ 20 ≤ (sc.G * sc.G ^ (c' + 20)) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg hG0Impl.le hPowEqPowPos_33.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0Impl.le sc.maxBound _) hG0Impl.le) 20
      _ = sc.G ^ ((c' + 20 + 1) * 20) := by rw [← pow_succ', ← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ hG1Impl hSmallIdentity_6
      _ ≤ sc.ω.Λ := invAnti
  let sc' : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := n', T := sc.T, e := (sc.T ^ (c' + 20))⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, existsComputableEffectiveCase := sc.existsComputableEffectiveCase, nBound := hAddEqSubAddCancel, hLogLeT := hLogEqBy_307.trans hTT, tEqLeSelfPowLe := sc.tEqLeSelfPowLe,
      maxBound := sc.maxBound, valuePos := inv_pos.2 hPowEqPowPos_33, addLeLog := hHouseEqBy_3, valuePos_2 := sc.valuePos_2, hPowBound_2 := hτ_le,
      hPowBound := hMaxEqBy_14 }
  have hcalcRelativeForm : ∀ (d : ℕ) (T₁ : ℝ), sc.T ≤ T₁ → T₁ ^ d ≤ sc.T ^ c → (β' * T₁) ^ d ≤ (g.β * sc.T) ^ c →
      SubringOrderExponentTestData d sc' g' T₁ := by
    intro d T₁ hLeMaxLeftIdentity_3 argumentInProof hSqrtBound_3
    have hLtOfLtOfLeIdentity_9 : 0 < T₁ := by linarith only [hLeMaxLeftIdentity_3, hT0Impl]
    refine ⟨hProd.trans hLeMaxLeftIdentity_3, hExpIdentity_107.trans hLeMaxLeftIdentity_3, argumentInProof.trans (hPowBound_72.trans (show g.β ≤ β' by linarith only [hMulIdentity_386, filterInProof_54])),
      hSqrtBound_3.trans hlo, hSqrtBound_3.trans hΛ, hSubringMembershipIdentity, fun q hq => ⟨(consValFinOne q hq).1, (consValFinOne q hq).2.trans ?_⟩, hOneIdentity_12⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [inv_anti₀ (pow_pos hLtOfLtOfLeIdentity_9 d) argumentInProof]) (Nat.cast_nonneg _)
  have hPowEqBy_514 : β' * sc.T ≤ (g.β * sc.T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hMulIdentity_316 hT0Impl.le
    have h4 : 4 * (g.β * sc.T ^ 2) ≤ g.β * (g.β * sc.T ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hLeTransIdentity_39]) (mul_nonneg filterInProof_54.le (sq_nonneg _))
    linarith only [h1, h4]
  have hPowEqBy_589 : (β' * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T) ^ c' ≤ ((g.β * sc.T) ^ 2) ^ c' :=
          pow_le_pow_left₀ (mul_pos hValueNeZero_48 hT0Impl).le hPowEqBy_514 c'
      _ = (g.β * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (coefficientNormInProof.trans hP1) (by omega)
  have hScEqBy_4 : (sc.T ^ (c' + 20))⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof (by omega))
  have hMaxEqBy_2 : padicAlgCl c' sc' g' :=
    ⟨⟨⟨inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof (by omega)), hInvAntiIdentity_4⟩,
      hcalcRelativeForm c' sc.T le_rfl (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowEqBy_589⟩,
      hPowEqBy_589.trans hbig, (pow_le_pow_right₀ hG1Impl (by omega)).trans invAnti, ⟨hEnvIdentity.1, hLogEqBy_307, hScEqBy_4⟩⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_17 : 1 ≤ β' * sc.T := one_le_mul_of_one_le_of_one_le (by linarith only [hMulIdentity_386, hLeTransIdentity_39]) coefficientNormInProof
  have hTT' : sc.T ≤ sc.T ^ (c' + 20) := le_self_pow₀ coefficientNormInProof (by omega)
  set Q : ℝ := (g.β * sc.T) ^ (c' + 21 + 1) with hQEqAdd
  have hQ1Impl : 1 ≤ Q := one_le_pow₀ (coefficientNormInProof.trans hP1)
  have hPowEqBy_647 : β' * sc.T ^ (c' + 20) ≤ Q := by
    have e2 : 4 * sc.T ^ (c' + 21) ≤ sc.T ^ (c' + 21 + 1) := by
      rw [pow_succ sc.T (c' + 21)]; nlinarith only [pow_pos hT0Impl (c' + 21), hTBound_2]
    have hPowEqLeSelfPow_11 : g.β ≤ g.β ^ (c' + 21 + 1) := le_self_pow₀ (by linarith only [hLeTransIdentity_39]) (by omega)
    calc β' * sc.T ^ (c' + 20) ≤ (4 * g.β * sc.T) * sc.T ^ (c' + 20) :=
          mul_le_mul_of_nonneg_right hMulIdentity_316 hPowEqPowPos_33.le
      _ = g.β * (4 * sc.T ^ (c' + 21)) := by ring
      _ ≤ g.β ^ (c' + 21 + 1) * sc.T ^ (c' + 21 + 1) :=
          mul_le_mul hPowEqLeSelfPow_11 e2 (mul_nonneg (by norm_num) (pow_pos hT0Impl _).le) (pow_pos filterInProof_54 _).le
      _ = Q := by rw [hQEqAdd, mul_pow]
  have hMulEqMulLeMulOfNonnegLeft_21 : β' * sc.T ≤ Q := (mul_le_mul_of_nonneg_left hTT' hValueNeZero_48.le).trans hPowEqBy_647
  have hIsClosedEqPreimage : (sc.T ^ (c' + 20)) ^ cF ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (le_trans (Nat.mul_le_mul_right cF (by omega)) hcF)
  have hPowEqBy_536 : (β' * sc.T ^ (c' + 20)) ^ cF ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T ^ (c' + 20)) ^ cF ≤ Q ^ cF := pow_le_pow_left₀ (mul_pos hValueNeZero_48 hPowEqPowPos_33).le hPowEqBy_647 cF
      _ = (g.β * sc.T) ^ ((c' + 21 + 1) * cF) := by rw [hQEqAdd, ← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (coefficientNormInProof.trans hP1) hcF
  set K0 : ℝ := (β' * sc.T) ^ c' with spaceDetIdentity
  have hOneLePowIdentity_11 : 1 ≤ K0 := one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe_17
  set E : ℕ := cF + c' * (n' + 2) with hBallIdentity_2
  have hSqrtBound_2 : 1 ≤ sc.Y ^ n' := one_le_pow₀ hHahnSeriesIdentity
  have hPowEqOneLePow_56 : 1 ≤ Q ^ E := one_le_pow₀ hQ1Impl
  set A : ℝ := qInProof * sc.Y ^ n' * Q ^ E with hAEqAdd
  have hA1 : 1 ≤ A :=
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ A := mul_le_mul (mul_le_mul hR1 hSqrtBound_2 zero_le_one hR0Impl.le) hPowEqOneLePow_56 zero_le_one
          (mul_nonneg hR0Impl.le (by linarith only [hSqrtBound_2]))
  have hA0Impl : 0 < A := by linarith only [hA1]
  have hMulEqMulComm : ∀ x : ℝ, ∀ e : ℕ, 0 ≤ x → x ≤ Q → e ≤ E → x ^ e ≤ Q ^ E := fun x e hx hxQ he =>
    (pow_le_pow_left₀ hx hxQ e).trans (pow_le_pow_right₀ hQ1Impl he)
  have hMulLeAlgebraicNumbers : ∀ y : ℝ, y ≤ Q ^ E → sc.Y ^ n' * y ≤ A := fun y hy => by
    calc sc.Y ^ n' * y ≤ sc.Y ^ n' * Q ^ E := mul_le_mul_of_nonneg_left hy (by linarith only [hSqrtBound_2])
      _ ≤ qInProof * (sc.Y ^ n' * Q ^ E) := le_mul_of_one_le_left (mul_nonneg (by linarith only [hSqrtBound_2]) (by linarith only [hPowEqOneLePow_56])) hR1
      _ = A := by rw [hAEqAdd, mul_assoc]
  set b : ℕ := n' + ⌈Real.logb 2 A⌉₊ with hBEqMatrix
  have hPowEqBy_223 : A ≤ 2 ^ b := by
    have h := powLeLogb_2 hA0Impl 0
    simp only [pow_zero, one_mul, logbInProof, mul_zero, zero_add] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  let k : Fin (m + 1) → ℕ := fun i => b + (m - (i : ℕ)) * logbInProof K0 m
  have hbkImpl : ∀ i, (2 : ℝ) ^ b ≤ 2 ^ k i := fun i => pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have h9Impl : ∀ i, qInProof * (β' * sc.T) ^ c' ≤ (2 : ℝ) ^ k i := fun i => by
    have h1 : (β' * sc.T) ^ c' ≤ sc.Y ^ n' * Q ^ E :=
      (hMulEqMulComm _ _ (mul_pos hValueNeZero_48 hT0Impl).le hMulEqMulLeMulOfNonnegLeft_21 ((Nat.le_mul_of_pos_right c' (by omega)).trans (Nat.le_add_left _ _))).trans
        (le_mul_of_one_le_left (by linarith only [hPowEqOneLePow_56]) hSqrtBound_2)
    calc qInProof * (β' * sc.T) ^ c' ≤ qInProof * (sc.Y ^ n' * Q ^ E) := mul_le_mul_of_nonneg_left h1 hR0Impl.le
      _ = A := by rw [hAEqAdd, mul_assoc]
      _ ≤ _ := hPowEqBy_223.trans (hbkImpl i)
  have h10Impl : ∀ i, sc.Y ^ n' * (β' * sc.T) ^ (c' * (n' + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    (hMulLeAlgebraicNumbers _ (hMulEqMulComm _ _ (mul_pos hValueNeZero_48 hT0Impl).le hMulEqMulLeMulOfNonnegLeft_21
      ((Nat.mul_le_mul_left c' (by omega : n' + 1 ≤ n' + 2)).trans (Nat.le_add_left _ _)))).trans (hPowEqBy_223.trans (hbkImpl i))
  have hPowIdentity_604 : ∀ i, sc.Y ^ n' * (β' * sc.T ^ (c' + 20)) ^ cF ≤ (2 : ℝ) ^ k i := fun i =>
    (hMulLeAlgebraicNumbers _ (hMulEqMulComm _ _ (mul_pos hValueNeZero_48 hPowEqPowPos_33).le hPowEqBy_647 (Nat.le_add_right _ _))).trans (hPowEqBy_223.trans (hbkImpl i))
  have hLogLePow_12 : Real.log Q ≤ Θ := by
    have : Real.log Q = ((c' : ℝ) + 22) * Real.log (g.β * sc.T) := by
      rw [hQEqAdd, Real.log_pow]; push_cast; ring
    rw [this]; exact hLogEqMulLeMulOfNonnegLeft
  have hLogLeAdd_3 : Real.log A ≤ Θ ^ 2 + n' * Θ + E * Θ := by
    have e : Real.log A = Real.log qInProof + n' * Real.log sc.Y + E * Real.log Q := by
      rw [hAEqAdd, Real.log_mul (mul_pos hR0Impl (pow_pos (by linarith only [hHahnSeriesIdentity]) n')).ne' (pow_pos (by linarith only [hQ1Impl]) E).ne',
        Real.log_mul hR0Impl.ne' (pow_pos (by linarith only [hHahnSeriesIdentity]) n').ne', Real.log_pow, Real.log_pow]
    rw [e]
    have h1 : (n' : ℝ) * Real.log sc.Y ≤ n' * Θ := mul_le_mul_of_nonneg_left hLogBound_41 hn0Impl
    have h2 : (E : ℝ) * Real.log Q ≤ E * Θ := mul_le_mul_of_nonneg_left hLogLePow_12 (Nat.cast_nonneg _)
    linarith only [integerInProof_27, h1, h2]
  have realInProof_80 : Real.log K0 ≤ c' * Θ := by
    rw [spaceDetIdentity, Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (mul_pos hValueNeZero_48 hT0Impl) hMulEqMulLeMulOfNonnegLeft_21).trans hLogLePow_12) hValueNonneg_36
  have hm : (m : ℝ) ≤ Θ := by
    have : (m : ℝ) ≤ r := by exact_mod_cast hS.hMLeR
    linarith only [this, hS.r_le]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hEcImpl : (E : ℝ) = cF + c' * (n' + 2) := by rw [hBallIdentity_2]; push_cast; ring
  have hPowEqLeTrans : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_right hLe_50 (sq_nonneg Θ); linarith only [this]
  have hLeTransIdentity_52 : Θ ≤ Θ ^ 3 := by linarith only [hsq, hPowEqLeTrans, hLe_50]
  have hPowIdentity_709 : Θ ^ 2 ≤ Θ ^ 3 := by linarith only [hsq, hPowEqLeTrans, hLe_50]
  have hLogEqMulNonneg : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLogIdentity_110 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hceil : ∀ x : ℝ, 1 ≤ x → (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ Real.log x + Real.log 2 := by
      intro x hx
      have h := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) hx)).le
      calc (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ (Real.logb 2 x + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h hl2Impl.le
        _ = Real.log x + Real.log 2 := by rw [Real.logb, add_mul, div_mul_cancel₀ _ hl2Impl.ne', one_mul]
    rw [Real.log_pow]
    have hki : (k i : ℝ) ≤ b + m * logbInProof K0 m := by
      have : k i ≤ b + m * logbInProof K0 m := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      exact_mod_cast this
    have hb : (b : ℝ) * Real.log 2 ≤ n' + Real.log A + 1 := by
      have h1 := hceil A hA1
      have h2 : (n' : ℝ) * Real.log 2 ≤ n' := mul_le_of_le_one_right hn0Impl hLogIdentity_110.le
      rw [hBEqMatrix]; push_cast; linarith only [h1, h2, hLogIdentity_110]
    have hd : (logbInProof K0 m : ℝ) * Real.log 2 ≤ 4 * m + c' * Θ + 1 := by
      have h1 := hceil K0 hOneLePowIdentity_11
      have h2 : (4 * m : ℝ) * Real.log 2 ≤ 4 * m := mul_le_of_le_one_right (by positivity) hLogIdentity_110.le
      simp only [logbInProof]; push_cast; linarith only [h1, h2, hLogIdentity_110, realInProof_80]
    have factorialInProof_2 : (k i : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 + m * ((logbInProof K0 m : ℝ) * Real.log 2) := by
      linarith only [mul_le_mul_of_nonneg_right hki hl2Impl.le]
    have hmdImpl : (m : ℝ) * ((logbInProof K0 m : ℝ) * Real.log 2) ≤ m * (4 * m + c' * Θ + 1) :=
      mul_le_mul_of_nonneg_left hd hm0
    have p1 : (n' : ℝ) * Θ ≤ 2 * Θ ^ 3 := by linarith only [mul_le_mul_of_nonneg_right hn' hFrameIdentity_4]
    have p2 : (c' : ℝ) * ((n' : ℝ) * Θ) ≤ c' * (2 * Θ ^ 3) := mul_le_mul_of_nonneg_left p1 hValueNonneg_36
    have p3Impl : (m : ℝ) * (4 * m + c' * Θ + 1) ≤ Θ * (4 * Θ + c' * Θ + 1) :=
      mul_le_mul hm (by linarith only [hm]) (by linarith only [mul_nonneg hValueNonneg_36 hFrameIdentity_4, hm0]) hFrameIdentity_4
    have primrecGtPair : (cF : ℝ) * Θ ≤ cF * Θ ^ 3 := mul_le_mul_of_nonneg_left hLeTransIdentity_52 hLogEqMulNonneg_12
    have primrecGt : (c' : ℝ) * Θ ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left hLeTransIdentity_52 hValueNonneg_36
    have mulVecAddMulVecSmul : (c' : ℝ) * Θ ^ 2 ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left hPowIdentity_709 hValueNonneg_36
    rw [hEcImpl] at hLogLeAdd_3
    have hmainImpl : (k i : ℝ) * Real.log 2 ≤ (3 + cF + 5 * c') * Θ ^ 3 := by
      linarith only [factorialInProof_2, hb, hmdImpl, hLogLeAdd_3, hn', p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul, hPowEqLeTrans, hsq, hLe_50]
    linarith only [hmainImpl, hB]
  have hFixingSubgroupEqIntermediateField : sc.τ ≤ ((sc.T ^ (c' + 20)) ^ cF)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.valuePos.le hT0Impl.le
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]; linarith only [sc.addLeLog, (div_le_one hT0Impl).mpr coefficientNormInProof, coefficientNormInProof]
    have hLe_54 : sc.τ ≤ sc.e :=
      sc.hPowBound_2.trans ((pow_le_of_le_one h0 h1 (by norm_num)).trans (div_le_self sc.valuePos.le coefficientNormInProof))
    exact hLe_54.trans (he.trans (inv_anti₀ (pow_pos hPowEqPowPos_33 _) hIsClosedEqPreimage))
  have hLogLePow_13 : ∀ i, (2 : ℝ) ^ k i ≤ Real.exp sc.T := fun i => by
    rw [← Real.exp_log (pow_pos two_pos (k i))]
    exact Real.exp_le_exp.mpr ((hLogEqMulNonneg i).trans (by linarith only [hTT, Real.rpow_nonneg hT0Impl.le (1 / 1000 : ℝ)]))
  have hOverEqArithmetic : SubringOrderExponentTestData cF sc' g' (sc.T ^ (c' + 20)) := hcalcRelativeForm cF _ hTT' hIsClosedEqPreimage hPowEqBy_536
  have h23 : 2 / sc.T ≤ 3 / sc.T := div_le_div_of_nonneg_right (by norm_num) hT0Impl.le
  have h12 : 1 / sc.T ≤ 2 / sc.T := div_le_div_of_nonneg_right (by norm_num) hT0Impl.le
  refine ⟨sc', g', k, hMaxEqBy_2, rfl, rfl, rfl, rfl, rfl, xLeIndicatorIdentity _, rfl, ?_, ?_,
    fun i => (Nat.le_add_right n' _).trans (Nat.le_add_right b _), addGtLogb hOneLePowIdentity_11 m b, h9Impl, h10Impl, hLogEqMulNonneg,
    iocIdentity_14 g', ?_⟩
  · rw [hExpEqMul]; linarith only [h23]
  · rw [hExpEqMul]; linarith only [h12]
  · exact ⟨fun i => (hF w sc' g' (sc.T ^ (c' + 20)) hTT' le_rfl hOverEqArithmetic (hPowEqBy_536.trans hbig) hFixingSubgroupEqIntermediateField hInvAntiIdentity_4 _ (2 ^ k i)
      (measurableConditionGt_10 sc'.n g'.β (g'.β * Real.exp (g'.K * g'.η))) (coneGt g' _)
      (coneLeOne _ _ _) (by push_cast; exact hPowIdentity_604 i) (by push_cast; exact hLogLePow_13 i)).some⟩

end ArtinLSeries.Filter
