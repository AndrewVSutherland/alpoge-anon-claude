module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.CoefficientNets.SubmoduleNeZeroCondition
public import P.ResidueBoxFamilies.CoefficientNets.LogLeMatrix
public import P.ResidueBoxFamilies.CoefficientNets.PowBound4
public import P.ResidueBoxFamilies.CoefficientNets.PowBound2
public import P.ResidueBoxFamilies.CoefficientNets.NumberFieldFinrankCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

def ArtinLSeriesCondition_15 : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C c : ℕ, 8 ≤ C ∧ 2 ≤ c ∧ ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl hMap : ℕ), kl ≤ i₀ → i₀ + hMap ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → hMap = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (matrixInProof_47 𝓔 N) ∧
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) (FamilyOperations.distDistBound (5 * m : ℝ≥0) id (mulNotMemNonunits 𝓔 N ϖ R)) (ResidueFamilyEstimates.oneInProof sc 6) ∧
        FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
            Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
              (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
              (C * m ^ 3 * √(ε * κ) + ResidueFamilyEstimates.oneInProof sc 7))

set_option maxHeartbeats 800000 in
theorem submoduleExtMatrix (hF : LogCondition_11) (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ArtinLSeriesCondition_15 := by
  obtain ⟨submoduleExt, cF, hFs⟩ := hF
  obtain ⟨FiniteDimensionalStarCondition, countableMvPolynomial, hmodImpl⟩ := NeZeroMeasureTheoryTheory_2.powBoundInProof_589
  obtain ⟨InrInlCondition, matrixInProof_11, hrank⟩ := NeZeroMeasureTheoryTheory_2.injectiveLeMul_2
  obtain ⟨DifferentiableCondition_2, matrixInProof_81, hMatrixPowBound⟩ := NeZeroMeasureTheoryTheory_2.powBoundInProof_778
  obtain ⟨cN, hmono⟩ := NeZeroMeasureTheoryTheory_2.logLeMatrix_4
  obtain ⟨hHjj_6, hHsz_7⟩ := NeZeroMeasureTheoryTheory_2.existsLogNeZero hH
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = submoduleExt + (InrInlCondition + DifferentiableCondition_2) * (submoduleExt + 2) + 211 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * A + 210 + FiniteDimensionalStarCondition + InrInlCondition + DifferentiableCondition_2 + submoduleExt + 10 := ⟨_, rfl⟩
  obtain ⟨cr, hcrImpl⟩ : ∃ cr : ℕ, cr = matrixInProof_11 + 10 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 1000 * C + cr + cF + countableMvPolynomial + matrixInProof_81 + cN + 20100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * K₀ + 2 * cN + 40 + hHjj_6 := ⟨_, rfl⟩
  refine ⟨K, fun ce hce => ?_⟩
  obtain ⟨c₂, hsup⟩ := hHsz_7 ce (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = K + c₂ := ⟨_, rfl⟩
  refine ⟨C, c, by omega, by omega, ?_⟩
  intro w sc g hR0Impl hWEqPolynomial hG hPowEqPowLePowRight he hT ε Θ m κ hε hSubMemPow hη hκ hm hmn hMBound_6 hLe_51 hLe_78 hY hΘ realInProof_72 hPowBound_3 ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ
    hLogIdentity_39 hKlEqLog N _ hN hLogBound_38
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have invLeInv : ∀ j, j ≤ K → ParWidthFactorialBoundTestData j sc g := fun j hj => ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono hj hR0Impl
  have hMvPolynomialEqPowLePowRight : ∀ j, j ≤ c → Θ ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hOneStrictBound_2 hj).trans hPowBound_3
  have hAddBound_15 : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : sc.T ^ c ≤ g.β := hWEqPolynomial.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
    exact one_le_mul_of_one_le_of_one_le (h2.trans h1) coefficientNormInProof
  have hGj : ∀ j, j ≤ c → (g.β * sc.T) ^ j ≤ sc.G := fun j hj => (pow_le_pow_right₀ hAddBound_15 hj).trans hG
  have hG1Impl : (1 : ℝ) ≤ sc.G := le_trans coefficientNormInProof sc.maxBound
  have hPowEqPowLePowRight_144 : ∀ j, j ≤ c → sc.G ^ j ≤ sc.ω.Λ := fun j hj => (pow_le_pow_right₀ hG1Impl hj).trans hPowEqPowLePowRight
  have hIntegrableGtMul : ∀ D : ℕ, D ≤ C → (D : ℝ) ≤ Θ := fun D hD => le_trans (by exact_mod_cast hD) realInProof_72
  have rowInProof_10 : Θ ^ (1000 * C) ≤ sc.T := hMvPolynomialEqPowLePowRight _ (by omega)
  have hPowEqPowPos_2 : 4 * Θ ≤ sc.T := by
    have h2 := hMvPolynomialEqPowLePowRight 2 (by omega)
    nlinarith only [h2, hΘ]
  have hEp : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := NeZeroMeasureTheoryTheory_2.powBoundInProof_228 (j := 1) (r := 2000) hOneStrictBound_2 hPowBound_3 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hAddLeFoldl := NeZeroMeasureTheoryTheory_2.logLePow_60 hΘ hPowBound_3 (by omega)
  have hHahnSeriesIdentity : Real.log sc.Y ≤ Θ := by
    rcases le_or_gt (Real.log sc.Y) 0 with h | h
    · linarith
    · have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
      nlinarith only [hn, h, hY]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneDivIdentity_3 : (10 : ℝ) ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hε hSubMemPow
    norm_num at h
    linarith
  have hPowEqLeCeil_8 : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := le_trans (one_le_pow₀ (by linarith)) hPowEqLeCeil_8
  have hMulEqBy_173 : 1 ≤ ε * (κ : ℝ) := by
    have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hPowEqLeCeil_8 hε.le, h1, hOneDivIdentity_3]
  have hs1 : (1 : ℝ) ≤ √(ε * κ) := Real.one_le_sqrt.mpr hMulEqBy_173
  have hcomapImpl : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have realInProof_62 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hm1
  have hPowEqOneLePow_40 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ realInProof_62
  have hSubringGtMvPolynomial : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcomapImpl) hPowEqOneLePow_40
  have hValueNonneg_48 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith only [hcomapImpl, hSubMemPow]
  have hPowEqBy_419 : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ ^ 3 := by
    have h1 : (m : ℝ) + 1 ≤ Θ * Θ := by nlinarith only [hMBound_6, hΘ]
    have h2 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ * Θ) := mul_le_mul hLe_51 h1 (by positivity) (by positivity)
    calc ((κ * (m + 1) : ℕ) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ Θ * (Θ * Θ) := h2
      _ = Θ ^ 3 := by ring
  have hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine hPowEqBy_419.trans ?_
    have h := NeZeroMeasureTheoryTheory_2.powBoundInProof_228 (j := 3) (r := 1000) hOneStrictBound_2 hPowBound_3 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hadmImpl : sc.T ^ c ≤ N := by
    refine le_trans ?_ hN
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hValueNonneg_48
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 hPowEqOneLePow_40)
  have hNF : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ coefficientNormInProof hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ (2 * m) := pow_le_pow_right₀ hValueNonneg_48 (by omega)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hPowEqOneLePow_40
      _ ≤ N := hN
  obtain ⟨𝓔, toNatInProof_18, hinj, heightLeFinrank, hallImpl⟩ := hFs w sc g (invLeInv cF (by omega)) (hGj cF (by omega)) (hPowEqPowLePowRight_144 cF (by omega)) hT
    ε Θ m κ hε hSubMemPow hη hκ hmn hMBound_6 hLe_51 hLe_78 hHahnSeriesIdentity hΘ (hIntegrableGtMul submoduleExt (by omega)) (hMvPolynomialEqPowLePowRight cF (by omega)) ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ hLogIdentity_39 hKlEqLog
    N (hNF submoduleExt (by omega) cF m (by omega) le_rfl) hLogBound_38 m hm le_rfl
  have hsz' : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    intro x α
    refine (heightLeFinrank x α).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity))
      (pow_le_pow_right₀ realInProof_62 (by omega)) (by positivity) (by positivity)
    exact_mod_cast (show submoduleExt ≤ C by omega)
  refine ⟨𝓔, toNatInProof_18, hinj, hsz', fun R hR1 hR2Impl => ?_⟩
  have hSubmoduleExtIdentity : (ϖ : ℝ) * Θ ^ submoduleExt ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) ϖ.2) hR1
  obtain ⟨equationInProof, hsupp⟩ := hallImpl R hSubmoduleExtIdentity hR2Impl
  have hTj : ∀ j, j ≤ c → sc.T ^ j ≤ N := fun j hj => (pow_le_pow_right₀ coefficientNormInProof hj).trans hadmImpl
  have hHsz_5 := hmodImpl C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (invLeInv K₀ (by omega)) hT hε hκ hMBound_6 hLe_51 hΘ realInProof_72
    (hMvPolynomialEqPowLePowRight K₀ (by omega)) hϖ hR1 hR2Impl hinj hsz' hLogBound_38 (hTj K₀ (by omega))
  refine ⟨equationInProof, hHsz_5, ?_⟩
  intro N₁ _ hN₁ hN₁' ζ hζ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have ht1Impl : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have ht0Impl : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr hT0Impl).ne'
  have ht2Impl : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one hT0Impl.le
    rw [← ht] at h
    nlinarith only [h, sc.tEqLeSelfPowLe]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ hT0Impl.le ht1Impl a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) ht2Impl a⟩
  have hPowEqOneLePow_59 : ∀ j, j ≤ c → (N₁ : ℝ) * sc.T ^ j ≤ N := by
    intro j hj
    calc (N₁ : ℝ) * sc.T ^ j ≤ (N₁ : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) hSubringGtMvPolynomial) (pow_le_pow_right₀ coefficientNormInProof hj) (by positivity)
            (by positivity)
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by ring
      _ ≤ N := hN₁
  have submoduleExt_15 : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N₁ := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ m * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ coefficientNormInProof hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ m := pow_le_pow_right₀ hValueNonneg_48 hr
      _ ≤ N₁ := hN₁'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = N₁ * t ^ (cN + 11) := ⟨_, rfl⟩
  haveI : NeZero Q := ⟨by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ ht0Impl)⟩
  have hPosOfNeZeroIdentity : ∀ j, j ≤ cN + 11 → (N₁ : ℝ) * sc.T ^ j ≤ Q := by
    intro j hj
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ coefficientNormInProof hj).trans (htp _).1) (by positivity)
  have hLogIdentity_16 : (Q : ℝ) ≤ N₁ * sc.T ^ (2 * (cN + 11)) := by
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have polynomialCondition_12 : (Q : ℝ) * sc.T ^ 10 ≤ N := by
    calc (Q : ℝ) * sc.T ^ 10 ≤ N₁ * sc.T ^ (2 * (cN + 11)) * sc.T ^ 10 := by gcongr
      _ = N₁ * sc.T ^ (2 * (cN + 11) + 10) := by ring
      _ ≤ N := hPowEqOneLePow_59 _ (by omega)
  have hLeTransIdentity_175 : (Q : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)) polynomialCondition_12
  have hHsz_3 : (N₁ : ℝ) ≤ Q := by simpa using hPosOfNeZeroIdentity 0 (by omega)
  have hLogLePow_12 : Real.log Q ≤ Θ := (Real.log_le_log (NeZeroMeasureTheoryTheory_2.nStrictBound_4 Q) hLeTransIdentity_175).trans hLogBound_38
  have logInProof_152 : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) := hLogLePow_12.trans hEp
  obtain ⟨τ, matrixInProof_982⟩ : ∃ τ : ℝ, τ = ((κ * (m + 1) : ℕ) : ℝ) / sc.T ^ 11 := ⟨_, rfl⟩
  have hPowEqLeTrans_45 : 0 < sc.T ^ 11 := by positivity
  have isSymmInProof_32 : 0 ≤ τ := by rw [matrixInProof_982]; positivity
  have hPowIdentity_830 : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ 11 :=
    hPowEqBy_419.trans ((hMvPolynomialEqPowLePowRight 3 (by omega)).trans (le_self_pow₀ coefficientNormInProof (by norm_num)))
  have hτ₁ : τ ≤ 1 := by rw [matrixInProof_982]; exact (div_le_one hPowEqLeTrans_45).mpr hPowIdentity_830
  have hAlgebraMapIdentity_16 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q := by
    rw [matrixInProof_982, div_mul_eq_mul_div, le_div_iff₀ hPowEqLeTrans_45]
    calc ((κ * (m + 1) * N₁ : ℕ) : ℝ) * sc.T ^ 11 = ((κ * (m + 1) : ℕ) : ℝ) * ((N₁ : ℝ) * sc.T ^ 11) := by
          push_cast; ring
      _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * Q := mul_le_mul_of_nonneg_left (hPosOfNeZeroIdentity 11 (by omega)) (by positivity)
  have hSMembership_3 : τ * Θ ^ C ≤ 1 := by
    rw [matrixInProof_982, div_mul_eq_mul_div, div_le_one hPowEqLeTrans_45]
    calc ((κ * (m + 1) : ℕ) : ℝ) * Θ ^ C ≤ Θ ^ 3 * Θ ^ C := by gcongr
      _ = Θ ^ (C + 3) := by ring
      _ ≤ sc.T := hMvPolynomialEqPowLePowRight _ (by omega)
      _ ≤ sc.T ^ 11 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hkp := NeZeroMeasureTheoryTheory_2.unfoldRpowLeOneLe isSymmInProof_32 hτ₁ hSMembership_3
  have hPowEqLeTrans_10 : ((10 : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ := by
    have h := submoduleExt_15 10 (by omega) c m le_rfl le_rfl
    push_cast at h
    exact h
  have hLogIdentity_194 : Real.log N₁ ≤ sc.T / 4 :=
    (Real.log_le_log (NeZeroMeasureTheoryTheory_2.nStrictBound_4 N₁) hHsz_3).trans (by linarith only [hLogLePow_12, hPowEqPowPos_2])
  have hSMemQ : NeZeroMeasureTheoryTheory_2.NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m Q :=
    hsup c (by omega) w sc g (invLeInv hHjj_6 (by omega)) hWEqPolynomial hG he hT Θ ε i₀ kl hMap m hΘ hPowBound_3 hY hε hSubMemPow hLe_78 hη existsDenCast hLogIdentity_7 hLogIdentity_39
      hKlEqLog hmn Q (hPowEqLeTrans_10.trans hHsz_3) (by linarith only [hLogLePow_12, hPowEqPowPos_2])
  have hsq : NeZeroMeasureTheoryTheory_2.NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m N₁ :=
    hsup c (by omega) w sc g (invLeInv hHjj_6 (by omega)) hWEqPolynomial hG he hT Θ ε i₀ kl hMap m hΘ hPowBound_3 hY hε hSubMemPow hLe_78 hη existsDenCast hLogIdentity_7 hLogIdentity_39
      hKlEqLog hmn N₁ hPowEqLeTrans_10 hLogIdentity_194
  have h0 : ∀ naturalInProof_46 : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc Q (icoIndicator_2 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (naturalInProof_46 α)) →
      Le (zMod_15 (𝓔 := 𝓔) (N₁ := Q)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
        (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (naturalInProof_46 α).toFamImpl)) ((submoduleExt : ℝ) * (m : ℝ) ^ 2 * √(ε * κ)) :=
    fun naturalInProof_46 hValueNonneg_2 => hsupp Q polynomialCondition_12 ((submoduleExt_15 submoduleExt (by omega) cF m (by omega) le_rfl).trans hHsz_3)
      (fun α Q₀ _ h₁ h₂ => NeZeroMeasureTheoryTheory_2.rowExistsIco hLogIdentity_7 le_rfl hSMemQ α Q₀ h₁ h₂) naturalInProof_46 hValueNonneg_2
  have hValueNonneg_56 := NeZeroMeasureTheoryTheory_2.valuePos_127 sc 7
  have hbase : 0 ≤ (submoduleExt : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) := by positivity
  have hk : ∀ k, k < m → ∀ ζ₂ : ∀ β : matrixInProof_2 κ k, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap β), (∀ β, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₂ β)) →
      Le (matrixZMod_8 (k := k) 𝓔 N (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
        (FamilyOperations.add (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0)) (FamImpl.smul ((4 * m + k : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ₂ β).toFamImpl)))
        (((InrInlCondition : ℝ) + DifferentiableCondition_2) * ((submoduleExt : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) + (m + 1) * ResidueFamilyEstimates.oneInProof sc 7)) := by
    intro k injRingHom ζ₂ hζ₂
    have hPowEqPowLtPowLeft : 0 ≤ ((m : ℝ) + 1) * ResidueFamilyEstimates.oneInProof sc 7 := by have := hValueNonneg_56.1; positivity
    rcases Nat.eq_zero_or_pos k with rfl | hk1Impl
    · have h := hMatrixPowBound C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (kl := kl) (hMap := hMap) (invLeInv K₀ (by omega)) hT hε hκ
        hMBound_6 hLe_51 hΘ realInProof_72 (hMvPolynomialEqPowLePowRight K₀ (by omega)) hϖ hR1 hR2Impl hinj hsz' hLogBound_38 (hTj K₀ (by omega)) rowInProof_10 hm
        (hPowEqOneLePow_59 K₀ (by omega)) hHsz_5 ζ₂ hζ₂
      refine FamilyOperations.actInProof h ?_
      have hAddLeZ_2 : (DifferentiableCondition_2 : ℝ) ≤ (InrInlCondition : ℝ) + DifferentiableCondition_2 := le_add_of_nonneg_left (Nat.cast_nonneg InrInlCondition)
      exact mul_le_mul hAddLeZ_2 (le_add_of_nonneg_left hbase) hPowEqPowLtPowLeft (by positivity)
    · have hHpost : (k : ℝ) ≤ m := by exact_mod_cast injRingHom.le
      have h := NeZeroMeasureTheoryTheory_2.neZeroSubmoduleExt         hFs hrank (c := c) (K₀ := K₀) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hcomapImpl (invLeInv K₀ (by omega)) (hGj cF (by omega)) (hPowEqPowLePowRight_144 cF (by omega)) hT hε hSubMemPow hη hκ hOneStrictBound_3 hmn
        hMBound_6 hLe_51 hLe_78 hHahnSeriesIdentity hΘ realInProof_72 (hMvPolynomialEqPowLePowRight K₀ (by omega)) rowInProof_10 existsDenCast hLogIdentity_7 hϖ hLogIdentity_39 hKlEqLog hinj hsz' hLogBound_38 (hTj K₀ (by omega)) hR1 hR2Impl
        hHsz_5 hN₁ (submoduleExt_15 submoduleExt (by omega) cF k (by omega) injRingHom.le) hsq hk1Impl injRingHom ζ₂ hζ₂
      refine FamilyOperations.actInProof h ?_
      have subfieldInvFun : (InrInlCondition : ℝ) ≤ (InrInlCondition : ℝ) + DifferentiableCondition_2 := le_add_of_nonneg_right (Nat.cast_nonneg DifferentiableCondition_2)
      exact mul_le_mul subfieldInvFun (by gcongr) (by positivity) (by positivity)
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc Q (NeZeroMeasureTheoryTheory_2.icoRow g i₀ kl hMap m m α.2), ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ α) := by
    choose ζ₁ hζ₁ using fun α : matrixInProof_2 κ m => NeZeroMeasureTheoryTheory_2.existsRow (kl := kl) hLogIdentity_7 hSMemQ m α.2
    exact ⟨ζ₁, hζ₁⟩
  have hrunImpl := NeZeroMeasureTheoryTheory_2.famSmul_3 hmn hLogIdentity_7 hT hAddLeFoldl hcard hSMemQ hsq (hPosOfNeZeroIdentity 10 (by omega)) logInProof_152 hHsz_5 isSymmInProof_32 hτ₁ hAlgebraMapIdentity_16
    h0 hk m le_rfl ζ₁ hζ₁
  have hfin := hmono hT hmn hLogIdentity_7 hAddLeFoldl hSMemQ (hPosOfNeZeroIdentity cN (by omega)) logInProof_152 ζ₁ ζ hζ₁ hζ hrunImpl hHsz_5 isSymmInProof_32 hτ₁ hAlgebraMapIdentity_16
  refine FamilyOperations.actInProof hfin ?_
  have hValueNonneg_40 := NeZeroMeasureTheoryTheory_2.powLeOne_5 (sc := sc) (k := 6) (by norm_num)
  have he2Impl := NeZeroMeasureTheoryTheory_2.powLeOne_5 (sc := sc) (k := 2) (by norm_num)
  have hPowEqRpowNonneg_7 := (NeZeroMeasureTheoryTheory_2.valuePos_127 sc 6).1
  have hValuePosIdentity_13 := (NeZeroMeasureTheoryTheory_2.valuePos_127 sc 2).1
  have hSqrtEqMulSelfSqrt : √((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hOneStrictBound_3, hm1]
    have h3 : Θ ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
      have h := NeZeroMeasureTheoryTheory_2.powBoundInProof_228 (j := 3) (r := 2000) hOneStrictBound_2 hPowBound_3 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    calc √((κ * (m + 1) : ℕ) : ℝ) ≤ √(((κ * (m + 1) : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx1])
      _ = ((κ * (m + 1) : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      _ ≤ Θ ^ 3 := hPowEqBy_419
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := h3
  have h6Impl : ResidueFamilyEstimates.oneInProof sc 6 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hSqrtEqMulSelfSqrt hPowEqRpowNonneg_7.le).trans hValueNonneg_40
  have h2 : ResidueFamilyEstimates.oneInProof sc 2 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hSqrtEqMulSelfSqrt hValuePosIdentity_13.le).trans he2Impl
  have hSubmoduleExtEqBy_3 : 2 * (submoduleExt : ℝ) + 2 * ((InrInlCondition : ℝ) + DifferentiableCondition_2) * ((submoduleExt : ℝ) + 2) + 632 ≤ C := by
    have h : 2 * submoduleExt + 2 * (InrInlCondition + DifferentiableCondition_2) * (submoduleExt + 2) + 632 ≤ C := by
      rw [hC, hA]
      linarith only []
    exact_mod_cast h
  exact NeZeroMeasureTheoryTheory_2.submoduleExtLePow hSubmoduleExtEqBy_3 hm1 hs1 hValueNonneg_56.1.le hValueNonneg_56.2 (by positivity) h6Impl (by positivity) h2 (Real.sqrt_nonneg _) hkp

end ArtinLSeries.CoefficientNets
