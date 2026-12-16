module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.ScNotNonemptyIffEqEmptyTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem powBoundInProof_1801 {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) {m k c : ℕ} (hm : 1 ≤ m)
    (hmkImpl : m * k ≤ c) : (b * u ^ m) ^ k ≤ (b * u) ^ c := by
  have hbu : 1 ≤ b * u := one_le_mul_of_one_le_of_one_le hb hu
  have hk : k ≤ m * k := by nlinarith
  calc (b * u ^ m) ^ k = b ^ k * u ^ (m * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ b ^ (m * k) * u ^ (m * k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) (by positivity)
    _ = (b * u) ^ (m * k) := by rw [mul_pow]
    _ ≤ (b * u) ^ c := pow_le_pow_right₀ hbu hmkImpl

theorem gcongrInProof_3 {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.ValFrameCondition Y ζ) (hζ : ζ ≤ ζ') : ω.ValFrameCondition Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem logLe_2 (sc : UltrafilterTendstoAtTopRepData) : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (sc.existsComputableEffectiveCase P hP).1.trans (sc.existsComputableEffectiveCase P hP).2

theorem xLeExp_10 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ Real.exp T) : x ≤ Real.exp (T / 2) := by
  have h2 : Real.exp T = Real.exp (T / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h
  exact (pow_le_pow_iff_left₀ hx (Real.exp_pos _).le (by norm_num)).mp h

theorem existsScExp (hS : NeZeroMeasurableConditionCondition) (cF N : ℕ) (hcF : 1 ≤ cF) (hN : 2 ≤ N) : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∃ sc' : UltrafilterTendstoAtTopRepData, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ N ∧
      sc'.e = (sc'.T ^ cF)⁻¹ ∧ sc.e ≤ sc'.e ∧ sc'.G = sc.G ∧ sc'.τ = sc.τ ∧ ParWidthFactorialBoundTestData cF sc' g ∧
      sc.Y ^ sc.n * (g.β * sc'.T) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2) ∧
      4 * g.β * Real.exp (sc.T / 2) ≤ Real.exp (3 * sc.T / 2) ∧
      ∀ (a : ℕ → ℝ → ℝ≥0) (Q₂ : ℕ) [NeZero Q₂], MeasurableCondition sc.n a → g.LamCondition a → (∀ j μ, a j μ ≤ 1) →
        Real.exp (3 * sc.T / 2) ≤ Q₂ → (Q₂ : ℝ) ≤ Real.exp (2 * sc.T) → Nonempty (w.AtTopMeasureCondition sc' Q₂ a) := by
  obtain ⟨cH, hH⟩ := cardBound_6 hS
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ N * cF := by nlinarith
  have hNM : N ≤ N * cF := by nlinarith
  have h0 : 0 ≤ N * cF * cH := Nat.zero_le _
  have hcM : N * cF ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have cardInProof_126 : N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hAddIdentity_411 : N * cF + N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hc4Impl : N * (cF * 4) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hCLeH : N * cF * cH ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hAddIdentity_35 : N * cF * (cH * 2) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hc2Impl : 2 ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  refine ⟨4 * (N * cF * (cH + 1)), fun w sc g hR hCoeffMemSubring => ?_⟩
  obtain ⟨⟨he, hArithmeticActionMemSubmodule⟩, hK, expInProof_150, hPowBound_72, hlo, hΛ, hfl, consValFinOne, hOneIdentity_12⟩ := hR
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hLtOfMulLtMulLeft := logLe_2 sc
  have hcY : (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) ≤ sc.Y := hlo.trans hLtOfMulLtMulLeft
  have hHahnSeriesIdentity : 1 ≤ sc.Y := (one_le_pow₀ hBaseIdentity_4).trans hcY
  have hY0Impl : 0 < sc.Y := by linarith
  have hSqrtBound_2 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos hY0Impl _)]
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr sc.hLogLeT
  have hDifferentiableOnIdentity : sc.Y ≤ Real.exp sc.T :=
    (le_self_pow₀ hHahnSeriesIdentity (by have := sc.nBound; omega)).trans hSqrtBound_2
  have hPowEqLeSelfPow_61 : sc.T ≤ sc.T ^ N := le_self_pow₀ coefficientNormInProof (by omega)
  have hPowEqPowLePowRight_201 : sc.T ^ N ≤ sc.T ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ coefficientNormInProof cardInProof_126
  have isPreconnectedInProof_12 : sc.T ^ (4 * (N * cF * (cH + 1))) ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) :=
    pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15) _
  have hPowIdentity_900 : sc.T ^ N ≤ sc.G := hPowEqPowLePowRight_201.trans (isPreconnectedInProof_12.trans hCoeffMemSubring)
  have hPowEqPowPos_27 : 0 < sc.T ^ N := pow_pos hT0Impl N
  have he0 : 0 < ((sc.T ^ N) ^ cF)⁻¹ := inv_pos.mpr (pow_pos hPowEqPowPos_27 cF)
  have hPowEqBy_320 : ((sc.T ^ N) ^ cF)⁻¹ ≤ 1 / sc.T ^ N := by
    rw [one_div]
    exact inv_anti₀ hPowEqPowPos_27 (le_self_pow₀ (one_le_pow₀ coefficientNormInProof) (by omega))
  have hee : sc.e ≤ ((sc.T ^ N) ^ cF)⁻¹ := by
    refine he.trans ?_
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hcM)
  have hEBound : sc.e / sc.T ≤ ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N := by
    have h1 : ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N = (sc.T ^ (N * cF + N))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_add]
    rw [h1]
    calc sc.e / sc.T ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
      _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
      _ ≤ (sc.T ^ (N * cF + N))⁻¹ := inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hAddIdentity_411)
  have hτ' : sc.τ ≤ (((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N) ^ 4 :=
    sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le) hEBound 4)
  have hValueNonneg_27 : (sc.G / ((sc.T ^ N) ^ cF)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound]
    refine le_trans ?_ sc.hPowBound
    exact pow_le_pow_left₀ (div_nonneg hG0Impl he0.le) (div_le_div_of_nonneg_left hG0Impl sc.valuePos hee) 20
  let sc' : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ N, e := ((sc.T ^ N) ^ cF)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, existsComputableEffectiveCase := sc.existsComputableEffectiveCase, nBound := sc.nBound, hLogLeT := sc.hLogLeT.trans hPowEqLeSelfPow_61,
      tEqLeSelfPowLe := sc.tEqLeSelfPowLe.trans hPowEqLeSelfPow_61, maxBound := hPowIdentity_900, valuePos := he0, addLeLog := hPowEqBy_320, valuePos_2 := sc.valuePos_2,
      hPowBound_2 := hτ', hPowBound := hValueNonneg_27 }
  have hT2Impl : (sc.T ^ N) ^ cF = sc.T ^ (N * cF) := (pow_mul _ _ _).symm
  have hPowEqLeSelfPow_14 : sc.T ≤ sc.T ^ (N * cF) := le_self_pow₀ coefficientNormInProof (by omega)
  have hMulLeAdd_3 : ∀ k : ℕ, N * cF * k ≤ 4 * (N * cF * (cH + 1)) →
      sc.ω.ValFrameCondition ⌊sc.lo⌋₊ ((sc.T ^ (N * cF)) ^ k)⁻¹ := by
    intro k hk
    refine gcongrInProof_3 consValFinOne (inv_anti₀ (pow_pos (pow_pos hT0Impl _) _) ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ coefficientNormInProof hk
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, rfl, hee, rfl, rfl, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨le_rfl, hArithmeticActionMemSubmodule⟩, hK.trans hPowEqLeSelfPow_61, expInProof_150.trans hPowEqLeSelfPow_61, ?_, ?_, ?_, hfl, ?_, hOneIdentity_12⟩
    · show (sc.T ^ N) ^ cF ≤ g.β
      rw [hT2Impl]
      exact (pow_le_pow_right₀ coefficientNormInProof hcM).trans hPowBound_72
    · exact (powBoundInProof_1801 hAddBound_15 coefficientNormInProof hN1 hcM).trans hlo
    · exact (powBoundInProof_1801 hAddBound_15 coefficientNormInProof hN1 hcM).trans hΛ
    · show sc.ω.ValFrameCondition ⌊sc.lo⌋₊ ((sc.T ^ N) ^ cF)⁻¹
      rw [hT2Impl, ← pow_one (sc.T ^ (N * cF))]
      exact hMulLeAdd_3 1 (by rw [mul_one]; exact hcM)
  ·
    show sc.Y ^ sc.n * (g.β * sc.T ^ N) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2)
    have hx0 : 0 ≤ (g.β * sc.T ^ N) ^ cF := by positivity
    have hPowLeX_3 : ((g.β * sc.T ^ N) ^ cF) ^ 4 ≤ sc.Y := by
      rw [← pow_mul]
      exact (powBoundInProof_1801 hAddBound_15 coefficientNormInProof hN1 hc4Impl).trans hcY
    have hxn : ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp (sc.T / 2) := by
      have h1 : (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4 ≤ Real.exp (sc.T / 2) ^ 4 := by
        calc (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4
            = (((g.β * sc.T ^ N) ^ cF) ^ 4) ^ (sc.n + 1) := by ring
          _ ≤ sc.Y ^ (sc.n + 1) := pow_le_pow_left₀ (by positivity) hPowLeX_3 _
          _ ≤ sc.Y ^ (sc.n * 2) := pow_le_pow_right₀ hHahnSeriesIdentity (by have := sc.nBound; omega)
          _ = (sc.Y ^ sc.n) ^ 2 := pow_mul _ _ _
          _ ≤ Real.exp sc.T ^ 2 := pow_le_pow_left₀ (by positivity) hSqrtBound_2 2
          _ = Real.exp (sc.T / 2) ^ 4 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp h1
    rw [pow_mul]
    calc sc.Y ^ sc.n * ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
          mul_le_mul hSqrtBound_2 hxn (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
  ·
    have hBBound_7 : g.β ^ 2 ≤ Real.exp sc.T := by
      calc g.β ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) coefficientNormInProof) 2
        _ ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ hBaseIdentity_4 hc2Impl
        _ ≤ Real.exp sc.T := hcY.trans hDifferentiableOnIdentity
    have hNotMemEraseIdentity := xLeExp_10 (by linarith) hBBound_7
    have h4 : (4 : ℝ) ≤ Real.exp (sc.T / 2) := by
      have := Real.add_one_le_exp (sc.T / 2); linarith [sc.tEqLeSelfPowLe]
    have hE0 : 0 ≤ Real.exp (sc.T / 2) := (Real.exp_pos _).le
    calc 4 * g.β * Real.exp (sc.T / 2)
        ≤ Real.exp (sc.T / 2) * Real.exp (sc.T / 2) * Real.exp (sc.T / 2) :=
          mul_le_mul (mul_le_mul h4 hNotMemEraseIdentity (by linarith) hE0) le_rfl hE0 (mul_nonneg hE0 hE0)
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  ·
    intro a Q₂ _ hst topInProof_65 hle hPosOfNeZeroIdentity hLogIdentity_16
    have hW : SubringOrderExponentTestData cH sc' g (sc.T ^ (N * cF)) := by
      refine ⟨hK.trans hPowEqLeSelfPow_14, expInProof_150.trans hPowEqLeSelfPow_14, ?_, ?_, ?_, hfl, ?_, hOneIdentity_12⟩
      · rw [← pow_mul]
        exact (pow_le_pow_right₀ coefficientNormInProof hCLeH).trans hPowBound_72
      · exact (powBoundInProof_1801 hAddBound_15 coefficientNormInProof hM1 hCLeH).trans hlo
      · exact (powBoundInProof_1801 hAddBound_15 coefficientNormInProof hM1 hCLeH).trans hΛ
      · exact hMulLeAdd_3 cH hCLeH
    have hAevalEqBy_2 : (g.β * sc.T ^ (N * cF)) ^ cH ≤ sc'.G :=
      (powBoundInProof_1801 hAddBound_15 coefficientNormInProof hM1 hCLeH).trans hCoeffMemSubring
    have hArithmeticActionIff : sc'.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
      show sc.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹
      have hMulEqMulNonneg_2 : 0 ≤ sc.e / sc.T := div_nonneg sc.valuePos.le hT0Impl.le
      have hMulLeOne_5 : sc.e / sc.T ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
      have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hT0Impl]; exact coefficientNormInProof)
      calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
        _ ≤ sc.e / sc.T := pow_le_of_le_one hMulEqMulNonneg_2 (hMulLeOne_5.trans he1) (by norm_num)
        _ ≤ sc.e := hMulLeOne_5
        _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
        _ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
            rw [← pow_mul]
            exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hCLeH)
    have prodMulDistribHprod : sc'.Y ^ sc'.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂ := by
      show sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂
      have hx2 : ((g.β * sc.T ^ (N * cF)) ^ cH) ^ 2 ≤ Real.exp sc.T := by
        rw [← pow_mul]
        exact (powBoundInProof_1801 hAddBound_15 coefficientNormInProof hM1 hAddIdentity_35).trans (hcY.trans hDifferentiableOnIdentity)
      have hx := xLeExp_10 (by positivity) hx2
      calc sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
            mul_le_mul hSqrtBound_2 hx (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Q₂ := hPosOfNeZeroIdentity
    have hQ : (Q₂ : ℝ) ≤ Real.exp sc'.T := by
      show (Q₂ : ℝ) ≤ Real.exp (sc.T ^ N)
      refine hLogIdentity_16.trans (Real.exp_le_exp.mpr ?_)
      calc 2 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.tEqLeSelfPowLe]
        _ ≤ sc.T ^ N := pow_le_pow_right₀ coefficientNormInProof hN
    have hTT : sc'.T ≤ sc.T ^ (N * cF) := by
      show sc.T ^ N ≤ sc.T ^ (N * cF)
      exact pow_le_pow_right₀ coefficientNormInProof hNM
    have hinv : (sc.T ^ (N * cF))⁻¹ ≤ sc'.e := by
      show (sc.T ^ (N * cF))⁻¹ ≤ ((sc.T ^ N) ^ cF)⁻¹
      rw [hT2Impl]
    exact hH w sc' g (sc.T ^ (N * cF)) hTT hinv hW hAevalEqBy_2 hArithmeticActionIff hArithmeticActionMemSubmodule a Q₂ hst topInProof_65 hle prodMulDistribHprod hQ

end ArtinLSeries.MatrixDimDimData.ScNotNonemptyIffEqEmptyTheory
