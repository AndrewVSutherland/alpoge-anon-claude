module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ScIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsScIdentitySc (c₂ cF : ℕ) (hc₂ : 1 ≤ c₂) : ∃ c₀ : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    w.RpowNonnegCondition c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : UltrafilterTendstoAtTopRepData, QuantitativeCondition_2 w sc sc₂ g c₂ cF := by
  obtain ⟨c, hc⟩ := scIdentity L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  refine ⟨c, fun w sc g hR hη => ?_⟩
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, hArithmeticActionMemSubmodule, mvPowerSeries_49, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have hScEqHT : (1 : ℝ) ≤ sc'.T := by linarith [sc'.tEqLeSelfPowLe]
  have hPowEqLtOfLtOfLe_3 : 0 < sc'.T := by linarith
  have hpowImpl : ∀ {a b : ℕ}, a ≤ b → sc'.T ^ a ≤ sc'.T ^ b := fun h => pow_le_pow_right₀ hScEqHT h
  have hinv : ∀ {a b : ℕ}, a ≤ b → (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    fun h => inv_anti₀ (by positivity) (hpowImpl h)
  have hMulZeroDistinct : 0 ≤ sc'.G := by linarith [sc'.maxBound]
  have hScEqHR : sc'.T ^ (4 * c₂ + 54 + cF) ≤ g.β := hR'.2.1.2.2.1
  obtain ⟨⟨-, -, h3, h4, h5, h6Impl, h7, h8Impl⟩, hPowIdentity_14, hAlgebraMapLeT⟩ :=
    PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w hR'.2 hScEqHT (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, ⟨hK, expInProof_150, -⟩⟩ := hR.1
  let sc₂ : UltrafilterTendstoAtTopRepData :=
    { sc' with
      e := (sc'.T ^ c₂)⁻¹
      valuePos := by positivity
      addLeLog := by
        rw [one_div]
        simpa using hinv (a := 1) (b := c₂) hc₂
      hPowBound_2 := by
        calc sc'.τ ≤ (sc'.T ^ (4 * c₂ + 54 + cF))⁻¹ := mvPowerSeries_49
          _ ≤ (sc'.T ^ ((c₂ + 1) * 4))⁻¹ := hinv (by omega)
          _ = ((sc'.T ^ c₂)⁻¹ / sc'.T) ^ 4 := by
            rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      hPowBound := by
        refine le_trans ?_ sc'.hPowBound
        refine pow_le_pow_left₀ (div_nonneg hMulZeroDistinct (by positivity)) ?_ 20
        exact div_le_div_of_nonneg_left hMulZeroDistinct sc'.valuePos (he ▸ hinv (by omega)) }
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hLogNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogBound_37 : Real.log sc.T ≤ sc.T := (Real.log_le_sub_one_of_pos hLtOfLtOfLeIdentity).trans (by linarith)
  have hValuePos_37 := g.hValuePos_2
  have hLe_71 := g.hLe_3
  have hPowBound_98 : g.η⁻¹ ≤ sc.T := (inv_le_comm₀ hLtOfLtOfLeIdentity hValuePos_37).1 hη
  have hm1 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) < Real.log sc.T / g.η + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hLogNonneg hValuePos_37.le)
  have hdivImpl : Real.log sc.T / g.η ≤ sc.T * sc.T := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hLogBound_37 hPowBound_98 (inv_nonneg.2 hValuePos_37.le) hLtOfLtOfLeIdentity.le
  have hLogIdentity_4 : ((logLeFloor g sc.T).K : ℝ) = (g.K : ℝ) + (⌈Real.log sc.T / g.η⌉₊ : ℝ) := by
    simp [logLeFloor]
  have hTLePow_2 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hAlgebraMapIdentity_48 : ((logLeFloor g sc.T).K : ℝ) ≤ sc'.T := by
    rw [hLogIdentity_4, hT]
    have : sc.T + sc.T * sc.T + 1 ≤ sc.T ^ 3 := by nlinarith
    linarith
  have hExpEqBy_54 : Real.exp ((logLeFloor g sc.T).K * (logLeFloor g sc.T).η) ≤ sc'.T := by
    have existsCongr : (logLeFloor g sc.T).η = g.η := rfl
    rw [hLogIdentity_4, existsCongr, hT, add_mul, Real.exp_add]
    have hLogEqBy_22 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η ≤ Real.log sc.T + g.η := by
      have := mul_le_mul_of_nonneg_right hm1.le hValuePos_37.le
      rwa [add_mul, div_mul_cancel₀ _ hValuePos_37.ne', one_mul] at this
    have hE : Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ 3 * sc.T := by
      calc Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ Real.exp (Real.log sc.T + g.η) :=
            Real.exp_le_exp.2 hLogEqBy_22
        _ = sc.T * Real.exp g.η := by rw [Real.exp_add, Real.exp_log hLtOfLtOfLeIdentity]
        _ ≤ sc.T * 3 := by
            gcongr
            calc Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
              _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ = 3 * sc.T := by ring
    calc Real.exp (g.K * g.η) * Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ sc.T * (3 * sc.T) :=
          mul_le_mul expInProof_150 hE (Real.exp_pos _).le hLtOfLtOfLeIdentity.le
      _ ≤ sc.T ^ 3 := by nlinarith
      _ ≤ sc.T ^ 30 := hTLePow_2
  have hScInProof_3 : SubringOrderExponentTestData c₂ sc₂ (logLeFloor g sc.T) sc₂.T := ⟨hAlgebraMapIdentity_48, hExpEqBy_54, h3, h4, h5, h6Impl, h7, h8Impl⟩
  have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound]
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ hScEqHT).trans hScEqHR
  have logInProof_149 : 1 ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le hAddBound_15 hScEqHT
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, hArithmeticActionMemSubmodule, mvPowerSeries_49.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (hpowImpl (by omega)) hG0Impl).trans hG,
    (pow_le_pow_right₀ logInProof_149 (by omega)).trans hFG, ?_⟩
  exact ⟨⟨⟨le_rfl, hArithmeticActionMemSubmodule⟩, hScInProof_3⟩, hScInProof_3, hPowIdentity_14, hAlgebraMapLeT⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
