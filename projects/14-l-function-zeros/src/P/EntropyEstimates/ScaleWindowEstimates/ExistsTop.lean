module

public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsScExp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory.ScLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def existsTop (sc : UltrafilterTendstoAtTopRepData) (k : ℕ) (hG : 4 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT.trans (by linarith [sc.tEqLeSelfPowLe])
  tEqLeSelfPowLe := by linarith [sc.tEqLeSelfPowLe]
  maxBound := hG
  valuePos := by have := sc.tEqLeSelfPowLe; positivity
  addLeLog := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.tEqLeSelfPowLe]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  valuePos_2 := sc.valuePos_2
  hPowBound_2 := by
    have hT : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
    refine sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  hPowBound := by
    have he0 := sc.valuePos
    have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound, sc.tEqLeSelfPowLe]
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by have := sc.tEqLeSelfPowLe; positivity
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 20) sc.hPowBound
    exact div_le_div_of_nonneg_left hG0Impl he0 (by linarith)

theorem zModEqComb (hS : NeZeroMeasurableConditionCondition) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (s : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      UltrafilterTendstoTendstoCharZero c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 → ∀ J : w.AtTopMeasureCondition s Q a,
        ∃ (hG : 4 * s.T ≤ s.G) (he : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹),
          (∃ J' : w.AtTopMeasureCondition (existsTop s k hG he) Q a, J'.Y = J.Y) ∧
          ∃ (Q₂ : ℕ) (_ : NeZero Q₂), 4 * (Q : ℝ) ≤ s.τ * Q₂ ∧ Real.log Q₂ ≤ 2 * s.T ∧
            Nonempty (w.AtTopMeasureCondition (existsTop s k hG he) Q₂ a) := by
  obtain ⟨cH, hH⟩ := cardBound_6 hS
  refine ⟨2 * cH * (2 * k + 3) + 4 * k + 40, ?_⟩
  intro w s g q₀ l L m a q _ hsetImpl Q _ hQ hLogLePow_12 J
  set C := 2 * cH * (2 * k + 3) + 4 * k + 40 with hC
  obtain ⟨⟨⟨he, hArithmeticActionMemSubmodule⟩, hW⟩, hG, -, -, -, -, -, -, -, hon, -, -, -⟩ := hsetImpl
  have hT := s.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ s.T := by linarith
  have hT0Impl : 0 < s.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have logInProof_149 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have hMulEqLeMulOfOneLeLeft_2 : s.T ≤ g.β * s.T := le_mul_of_one_le_left hT0Impl.le hβ
  have hPowEqLeTrans_23 : 4 * s.T ≤ s.T ^ 2 := by nlinarith
  have hFinrankIdentity_5 : ∀ j : ℕ, (4 * s.T) ^ j ≤ s.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hPowEqLeTrans_23 j
  have subgroupInProof_13 : 4 * s.T ≤ s.G := by
    calc 4 * s.T ≤ s.T ^ 2 := hPowEqLeTrans_23
      _ ≤ (g.β * s.T) ^ 2 := pow_le_pow_left₀ hT0Impl.le hMulEqLeMulOfOneLeLeft_2 2
      _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ logInProof_149 (by omega)
      _ ≤ s.G := hG
  have hA : 4 * (4 * s.T) ^ (k + 1) ≤ s.T ^ C := by
    calc 4 * (4 * s.T) ^ (k + 1) ≤ s.T * s.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (hFinrankIdentity_5 _) (by positivity) hT0Impl.le
      _ = s.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ s.T ^ C := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hpos : 0 < 4 * (4 * s.T) ^ (k + 1) := by positivity
  have hBijectiveKerEqSpanEq : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹ := by
    have h1 : (s.T ^ C)⁻¹ ≤ (4 * (4 * s.T) ^ (k + 1))⁻¹ := inv_anti₀ hpos hA
    have h2 : 4 * (4 * (4 * s.T) ^ (k + 1))⁻¹ = ((4 * s.T) ^ (k + 1))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    linarith
  refine ⟨subgroupInProof_13, hBijectiveKerEqSpanEq, ?_, ?_⟩
  · exact ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w J (sc' := existsTop s k subgroupInProof_13 hBijectiveKerEqSpanEq) rfl rfl rfl rfl (by show s.T ≤ 4 * s.T; linarith)
      (by show s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹; linarith [s.valuePos]) le_rfl le_rfl J.hat
  have sizesInProof_6 : (2 * (k + 1) + 1) * cH ≤ C := by
    have e1 : (2 * (k + 1) + 1) * cH = cH * (2 * k + 3) := by ring
    have e2 : 2 * cH * (2 * k + 3) = 2 * (cH * (2 * k + 3)) := by ring
    rw [e1, hC, e2]
    generalize cH * (2 * k + 3) = x
    omega
  have arithmeticSubmoduleMatrix_87 : 2 * ((k + 1) * cH) ≤ C := by
    have e3Impl : 2 * ((k + 1) * cH) + cH = (2 * (k + 1) + 1) * cH := by ring
    omega
  have hlam : (C : ℝ) * Real.log (g.β * s.T) ≤ s.T := by
    have hPowEqPowPos_20 : 0 < (g.β * s.T) ^ C := pow_pos (by linarith) C
    have h1 : Real.log ((g.β * s.T) ^ C) ≤ Real.log s.Y :=
      Real.log_le_log hPowEqPowPos_20 (hW.2.2.2.1.trans s.logLe_2)
    rw [Real.log_pow] at h1
    linarith [s.logBound_47]
  have hLamNonneg_2 : 0 ≤ Real.log (g.β * s.T) := Real.log_nonneg logInProof_149
  have hLogBound_52 : Real.log g.β ≤ Real.log (g.β * s.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) coefficientNormInProof)
  have hLogEqLogNonneg_45 : 0 ≤ Real.log g.β := Real.log_nonneg hβ
  have hValueNonneg_96 : (20 : ℝ) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20 ≤ C by omega)) hLamNonneg_2
  have hCLeH_2 : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; push_cast; linarith) hLamNonneg_2
  have hScEqHT : 4 * s.T ≤ (4 * s.T) ^ (k + 1) := le_self_pow₀ (by linarith) (by omega)
  have hLogLeAdd_3 : Real.log (4 * s.T) ≤ 2 * Real.log (g.β * s.T) := by
    calc Real.log (4 * s.T) ≤ Real.log (s.T ^ 2) := Real.log_le_log (by positivity) hPowEqLeTrans_23
      _ = 2 * Real.log s.T := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.log (g.β * s.T) := by linarith [Real.log_le_log hT0Impl hMulEqLeMulOfOneLeLeft_2]
  have hLogEqBy_95 : Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (g.β * s.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  set M1Impl : ℝ := 4 * Q * g.β with hM1
  set M2 : ℝ := s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH with hM2
  have hPowIdentity_149 : 1 ≤ M1Impl := by rw [hM1]; nlinarith
  have hLogEqBy_102 : Real.log M1Impl ≤ 3 * s.T / 2 := by
    rw [hM1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    linarith
  have hLogEqBy_81 : Real.log M2 ≤ 3 * s.T / 2 := by
    have hY0Impl : 0 < s.Y := by linarith [s.logLe]
    rw [hM2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (cH : ℝ) * ((2 * k + 3) * Real.log (g.β * s.T)) :=
      mul_le_mul_of_nonneg_left hLogEqBy_95 (Nat.cast_nonneg _)
    have h2 := s.hLogLeT
    nlinarith
  set M : ℝ := max M1Impl M2 with hM
  have hLeMaxLeftIdentity_5 : 1 ≤ M := hPowIdentity_149.trans (le_max_left _ _)
  have hMeasureLeAdd : Real.log M ≤ 3 * s.T / 2 := by
    rcases le_total M1Impl M2 with h | h
    · rw [hM, max_eq_right h]; exact hLogEqBy_81
    · rw [hM, max_eq_left h]; exact hLogEqBy_102
  have hPosOfNeZeroIdentity_4 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  haveI : NeZero ⌈M⌉₊ := ⟨hPosOfNeZeroIdentity_4.ne'⟩
  have hLeCeilIdentity_5 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hMulEqCeilLtAddOne : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hLogIdentity_22 : Real.log (⌈M⌉₊ : ℝ) ≤ 2 * s.T := by
    have h1 := Real.log_le_log (by positivity) hMulEqCeilLtAddOne
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  refine ⟨⌈M⌉₊, inferInstance, ?_, hLogIdentity_22, ?_⟩
  · have h1 : M1Impl ≤ (⌈M⌉₊ : ℝ) := (le_max_left _ _).trans hLeCeilIdentity_5
    have hAlgebraMapIdentity_9 : 1 ≤ s.τ * g.β := by
      have := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule (by linarith : (0 : ℝ) ≤ g.β)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    calc 4 * (Q : ℝ) ≤ 4 * Q * (s.τ * g.β) := le_mul_of_one_le_right (by positivity) hAlgebraMapIdentity_9
      _ = s.τ * M1Impl := by rw [hM1]; ring
      _ ≤ s.τ * ⌈M⌉₊ := mul_le_mul_of_nonneg_left h1 s.valuePos_2.le
  · have hpowImpl : ((4 * s.T) ^ (k + 1)) ^ cH ≤ s.T ^ C := by
      rw [← pow_mul]; exact (hFinrankIdentity_5 _).trans (pow_le_pow_right₀ coefficientNormInProof arithmeticSubmoduleMatrix_87)
    have hb : (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (g.β * s.T) ^ C := by
      calc (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ ((g.β * s.T) ^ (2 * (k + 1) + 1)) ^ cH := by
            apply pow_le_pow_left₀ (by positivity)
            calc g.β * (4 * s.T) ^ (k + 1) ≤ g.β * s.T ^ (2 * (k + 1)) :=
                  mul_le_mul_of_nonneg_left (hFinrankIdentity_5 _) (by linarith)
              _ ≤ g.β ^ (2 * (k + 1) + 1) * s.T ^ (2 * (k + 1) + 1) :=
                  mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity)
                    (by positivity)
              _ = (g.β * s.T) ^ (2 * (k + 1) + 1) := (mul_pow _ _ _).symm
        _ = (g.β * s.T) ^ ((2 * (k + 1) + 1) * cH) := by rw [← pow_mul]
        _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ logInProof_149 sizesInProof_6
    have he1 : s.e ≤ 1 := s.addLeLog.trans (by rw [div_le_one hT0Impl]; exact coefficientNormInProof)
    have hτ : s.τ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := by
      have h1 : s.e / s.T ≤ s.e := div_le_self s.valuePos.le coefficientNormInProof
      have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
        pow_le_of_le_one (div_nonneg s.valuePos.le hT0Impl.le) (h1.trans he1) (by norm_num)
      have h3 : (s.T ^ C)⁻¹ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) hpowImpl
      exact s.hPowBound_2.trans (h2.trans (h1.trans (he.trans h3)))
    have hexpImpl : (⌈M⌉₊ : ℝ) ≤ Real.exp (4 * s.T) := by
      rw [← Real.exp_log (by exact_mod_cast hPosOfNeZeroIdentity_4 : (0 : ℝ) < ⌈M⌉₊)]
      exact Real.exp_le_exp.2 (by linarith)
    have hQb : s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans hLeCeilIdentity_5
    have hStepIdentity_2 : SubringOrderExponentTestData cH s g ((4 * s.T) ^ (k + 1)) :=
      tInProof hW ((by linarith : s.T ≤ 4 * s.T).trans hScEqHT) hpowImpl hb
    exact hH w (existsTop s k subgroupInProof_13 hBijectiveKerEqSpanEq) g ((4 * s.T) ^ (k + 1)) hScEqHT le_rfl hStepIdentity_2 (hb.trans hG) hτ hArithmeticActionMemSubmodule a ⌈M⌉₊
      J.of_applyInProof hon J.le_one hQb hexpImpl

end ArtinLSeries.InvAntiPowLeOfLeOneTheory.ScLeOneTheory
