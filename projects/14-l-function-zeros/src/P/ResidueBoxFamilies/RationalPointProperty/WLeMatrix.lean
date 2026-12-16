module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLog
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictGtCard
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLeCard
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries2
public import P.ResidueBoxFamilies.RationalPointProperty.ExpBound
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.SubringMatrixCondition_2.MPosExistsPrimeLtAndLeTwoMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

theorem wLeMatrix_2 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ),
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ (W : ℕ) [NeZero W], (16 / ε) ^ m * sc.T ^ c ≤ W → W ≤ N →
    ∃ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η), ∀ α, NeZeroSubmoduleZModData (ζ α) := by
  obtain ⟨mvPolynomialBound, hC⟩ := ArtinLSeries.MatrixDimDimData.logLeArtinLSeries hH
  refine ⟨mvPolynomialBound, fun ce hce => ⟨max mvPolynomialBound 2, fun C c hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R hS W _ hW hWDvdN
  have hcCImpl : mvPolynomialBound ≤ c := le_trans (le_max_left _ _) hc
  have hc2Impl : 2 ≤ c := le_trans (le_max_right _ _) hc
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowEqPowLePowRight_17 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 hc2Impl).trans hS.hPowBound_11
  have hPowBound_3 : Θ ≤ sc.T / 4 := by nlinarith
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T := by nlinarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hε0 : 0 < ε := hS.ε_pos
  obtain ⟨-, -, hPowBound_72, -⟩ := hS.wide
  have hAddBound_15 : (1 : ℝ) ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : (1 : ℝ) ≤ (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T :=
    one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have he : sc.e ≤ (sc.T ^ mvPolynomialBound)⁻¹ := by
    rw [hS.isDedekindDomainNeIsIntegral.fderivEqElim]
    exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hce)
  have hG : ((expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap).β * sc.T) ^ mvPolynomialBound ≤ sc.G :=
    (pow_le_pow_right₀ logInProof_149 hcCImpl).trans hS.hExistsCongrBound
  have hByIdentity_449 : (1 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]; linarith [hS.cardDepLe]
  have hn0Impl : ⌊4 / ε⌋₊ ≠ 0 := (Nat.floor_pos.2 hByIdentity_449).ne'
  obtain ⟨q₀, hq₀, hExistsPrimeLtAndLeTwoMulExp_2, hExistsPrimeLtAndLeTwoMulExp_3⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn0Impl
  have hByIdentity_344 : 4 / ε ≤ q₀ := by
    have h1 := Nat.lt_floor_add_one (4 / ε)
    have h2 : ((⌊4 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast hExistsPrimeLtAndLeTwoMulExp_2
    linarith
  have hByIdentity_802 : (q₀ : ℝ) ≤ 8 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * (⌊4 / ε⌋₊ : ℝ) := by exact_mod_cast hExistsPrimeLtAndLeTwoMulExp_3
    have h2 : (⌊4 / ε⌋₊ : ℝ) ≤ 4 / ε := Nat.floor_le (by linarith)
    have h3 : 8 / ε = 2 * (4 / ε) := by ring
    linarith
  have h8Impl : 8 / ε ≤ 8 * Θ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.hLe_39 (by norm_num)
  have hLeSelfPowIdentity_2 : Θ ≤ sc.T / 100 := by nlinarith
  have hMulLeMulOfNonnegLeftIdentity_3 : (q₀ : ℝ) ≤ sc.T := by linarith
  have expInProof_148 : (q₀ : ℝ) ≤ 16 / ε :=
    hByIdentity_802.trans ((div_le_div_iff_of_pos_right hε0).2 (by norm_num))
  have hexpImpl : Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) := by
    have h1 := NatCastCeilEqCeilToNNRealOneTheory.expBound_134 hS.hη hS.existsCongr hε0 hS.cardDepLe hS.hLogIdentity hS.finCasesEq
    have h2 : (3 : ℝ) / 4 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hcoordEach_2
      linarith
    have h3 : 3 / ε = 4 / ε * (3 / 4) := by ring
    have h4 : 4 / ε * (3 / 4) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
      mul_le_mul hByIdentity_344 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hqW : (q₀ : ℝ) ^ m * sc.T ^ mvPolynomialBound ≤ W := by
    have h1 : (q₀ : ℝ) ^ m ≤ (16 / ε) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) expInProof_148 m
    have h2 : sc.T ^ mvPolynomialBound ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hcCImpl
    calc (q₀ : ℝ) ^ m * sc.T ^ mvPolynomialBound ≤ (16 / ε) ^ m * sc.T ^ c :=
          mul_le_mul h1 h2 (pow_pos hT0Impl _).le (pow_pos (div_pos (by norm_num) hε0) _).le
      _ ≤ W := hW
  have hMvPolynomialPrimeCompl : Real.log W ≤ sc.T / 4 := by
    have hW1Impl : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne W)
    have h1 : Real.log W ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast hWDvdN)
    linarith [hS.expBound_3]
  have key : ∀ α : matrixInProof_2 κ m, ∃ ζ : NeZeroFamZModCellData w sc W ((logbPrimeSmul m η (-(kl : ℤ)) α.2).of_applyInProof h η), NeZeroSubmoduleZModData ζ := by
    intro α
    obtain ⟨hon, hst, hle, -⟩ :=
      NatCastCeilEqCeilToNNRealOneTheory.ofApplyLeLog hS.hh hS.hη hS.existsCongr hε0 hS.cardDepLe hS.m_pos hS.hLogIdentity hS.finCasesEq (α.2 : ℕ)
    refine hC w sc (expMulPos h η hS.hh hS.hη hS.existsCongr kl hMap) ⟨⟨he, hS.hExistsCongrBound_2⟩, ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hS.wide hcCImpl⟩ hG
      q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 0 (kl + hMap) (zero_add _).le hexpImpl _ m hS.natAbsLeSubgroup hst hle hon ?_ W hqW hMvPolynomialPrimeCompl
    intro j μ hNeInProof
    by_contra hno
    apply hNeInProof
    refine hon.2 j μ fun i hi hμ => hno ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, ?_⟩, hμ⟩
    rw [zero_add]; exact hi
  choose ζ hζ using key
  exact ⟨ζ, hζ⟩

end ArtinLSeries.Base.SubringMatrixCondition_2.MPosExistsPrimeLtAndLeTwoMulTheory
