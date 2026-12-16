module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries2
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory.CeilNonnegThinTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem logLeOfApply (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (M m q₃ : ℕ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η M → (m : ℝ) ≤ sc.n →
    sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    ∀ P : MatrixInProof, P.SubringLamCondition m 0 (logInProof_3 η) →
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ Θ →
        ∃ ζ : NeZeroFamZModCellData w sc Q (P.of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.AtTopMeasureCondition sc Q (P.of_applyInProof h η))) := by
  obtain ⟨mvPolynomialBound, hC⟩ := ArtinLSeries.MatrixDimDimData.logLeArtinLSeries hH
  refine ⟨mvPolynomialBound, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hH ce
  refine ⟨max (max mvPolynomialBound cF) 2, fun c hc => ?_⟩
  have hcCImpl : mvPolynomialBound ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc2Impl : 2 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η M m q₃ hS hSt hm hValueNonneg_42 P hP
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hS.hPowLeH
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hhT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hValueNonneg_21 := hSt.subringMembershipIdentity
  have hLe_71 := hSt.arithmeticPos
  have hLe_62 : η ≤ 1 / 50 := hLe_71.trans (by norm_num)
  have hmN : m ≤ sc.n := by exact_mod_cast hm
  have hPowEqPowLtOne : (7 : ℝ) ≤ sc.Y := sc.logLe
  have hLe_50 := hSt.ge
  have hPowBound_3 : Θ ≤ sc.T / 4 := by
    have h2 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc2Impl).trans hSt.pow_le
    nlinarith
  have hLogEqCeilNonneg : 0 ≤ logInProof_3 η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hValueNonneg_21.le)
  have hLogEqCeilLtAddOne_7 : ((logInProof_3 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
  set K : ℕ := (logInProof_3 η).toNat with hLogIdentity_4
  have hSubgroupBound : (K : ℤ) = logInProof_3 η := Int.toNat_of_nonneg hLogEqCeilNonneg
  have hMulDistinct_2 : (K : ℝ) = ((logInProof_3 η : ℤ) : ℝ) := by rw [← hSubgroupBound]; norm_cast
  have hLogEqLogLtLog : Real.log 1.8 ≤ 0.7 := by
    have h1 : Real.log 1.8 ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have hLogEqLogNonneg_24 : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have hOneLeMul_2 : (K : ℝ) ≤ sc.T := by
    have h1 : Real.log 1.8 / η ≤ Real.log 1.8 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSt.eta hLogEqLogNonneg_24
    nlinarith
  have expInProof_150 : (K : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right hLogEqCeilLtAddOne_7 hValueNonneg_21
    have h2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    rw [hMulDistinct_2]; linarith
  have hExpEqExpLeExp_5 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have hExpEqBy_10 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    nlinarith [Real.exp_pos η]
  have hExpEqExpLeExp : Real.exp ((K : ℝ) * η) ≤ 1.81 := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr expInProof_150
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.81 := by linarith
  let g : TendstoFinsetSumCondition := ⟨h, η, K, listHeightLog, hValueNonneg_21, hLe_62⟩
  have hW : SubringOrderExponentTestData c sc g sc.T :=
    ⟨hOneLeMul_2, by show Real.exp ((K : ℝ) * η) ≤ sc.T; linarith [sc.tEqLeSelfPowLe], hS.hPowLeH, hS.mulBoundInProof_2, hS.hPowBound,
      hS.realInProof_7, hS.thin, hS.powBoundInProof_17⟩
  have hon : g.LamCondition (P.of_applyInProof h η) := MatrixInProof.ofApply_2 hP g le_rfl hSubgroupBound.ge
  have hle1 : ∀ j μ, P.of_applyInProof h η j μ ≤ 1 := by
    intro j μ; unfold MatrixInProof.of_applyInProof; split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨fun Q _ hQ logInProof_156 => ?_, fun Q _ hQ logInProof_156 => ?_⟩
  · have heC : sc.e ≤ (sc.T ^ mvPolynomialBound)⁻¹ := by
      rw [hS.fderivEqElim]; exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hce)
    have invLeInv : ParWidthFactorialBoundTestData mvPolynomialBound sc g := ⟨⟨heC, hS.hLe_13⟩, ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hW hcCImpl⟩
    have conjInProof : (g.β * sc.T) ^ mvPolynomialBound ≤ sc.G := (pow_le_pow_right₀ hhT hcCImpl).trans hS.hPowBound_5
    have hWithZeroIdentity_2 : Real.exp ((K : ℝ) * g.η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
      have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe
      show Real.exp ((K : ℝ) * η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T)
      push_cast; linarith
    have hByIdentity_462 : ∀ j μ, P.of_applyInProof h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + K), μ ∈ g.tendstoGtElimDistinct i := by
      intro j μ hNeInProof
      by_contra hno
      apply hNeInProof
      apply hon.2 j μ
      intro i hi hμ
      exact hno ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simp only [zero_add]; exact hi⟩, hμ⟩
    have hq : ((2 : ℕ) : ℝ) ^ m * sc.T ^ mvPolynomialBound ≤ Q := by
      have h1 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
        (pow_le_pow_right₀ (by norm_num) hmN).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      have h2 : sc.T ^ mvPolynomialBound ≤ (h * sc.T) ^ c :=
        (pow_le_pow_left₀ hT0Impl.le (by nlinarith) mvPolynomialBound).trans (pow_le_pow_right₀ hhT hcCImpl)
      have h3 : (2 : ℝ) ^ m * sc.T ^ mvPolynomialBound ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul h1 h2 (pow_pos hT0Impl _).le (pow_nonneg (by linarith) _)
      push_cast; linarith
    exact hC w sc g invLeInv conjInProof 2 Nat.prime_two (by push_cast; linarith [sc.tEqLeSelfPowLe]) 0 K
      (Nat.zero_add K).le hWithZeroIdentity_2 (P.of_applyInProof h η) m hmN (MatrixInProof.measurableConditionOfApply hP h η) hle1 hon
      hByIdentity_462 Q hq (logInProof_156.trans hPowBound_3)
  · have hLogIdentity_154 : P.SubringLamCondition sc.n 0 (logInProof_3 η) :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hmN.trans hj), hP.2.2.2⟩
    have errInProof_15 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hhT hcF).trans hS.hPowBound_5
    have hCardIdentity_5 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
      have h2 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hhT hcF
      have h3 : sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      show sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ Q
      linarith
    exact hF w sc g (ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hW hcF) errInProof_15 hS.fderivEqElim hS.hLe_13 (P.of_applyInProof h η) Q
      (MatrixInProof.measurableConditionOfApply hLogIdentity_154 h η) hon hle1 hCardIdentity_5 logInProof_156

end ArtinLSeries.RampProfiles.PowLeNamesTheory.CeilNonnegThinTheory
