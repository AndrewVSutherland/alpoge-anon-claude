module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.TowerConstants.LamNeZeroCondition
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroLogCondition
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.TowerConstants.ExistsNeZeroLogCondition
public import P.GaloisPrimeEstimates.TowerConstants.PowBound
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.TowerConstants.PowBound3
public import P.GaloisPrimeEstimates.TowerConstants.ExpBound
public import P.GaloisPrimeEstimates.TowerConstants.HyposMGe
public import P.GaloisPrimeEstimates.TowerConstants.MGeOneLeMulOfOneLeOfOneLe
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem quantitativeMax (hL : NeZeroLogCondition L) (hP : NeZeroAlgebraMapCondition L) (hR : LamNeZeroCondition L) : AlgebraMapLogCondition L := by
  obtain ⟨zMod_274, hIdealIdentity_9, absoluteValueInProof_13⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.existsNeZeroLogCondition L hP
  obtain ⟨hQuantitativePowBound, hHbasisApplyFinrankBound, logHeightInProof_8⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.powBoundInProof_150 L hL hP hR
  have hκ : 10 ≤ max zMod_274 hQuantitativePowBound := le_trans hIdealIdentity_9 (le_max_left _ _)
  obtain ⟨c, c', hc, hAddLeFoldl⟩ := expBound_41 (max zMod_274 hQuantitativePowBound) hκ
  have hCoefficientNormEqMulPos : 0 < (c' + 1) * max zMod_274 hQuantitativePowBound := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hAlgebraMapEqBy_8 : c' ≤ (c' + 1) * max zMod_274 hQuantitativePowBound :=
    le_trans (by omega : c' ≤ (c' + 1) * 1) (Nat.mul_le_mul_left _ (by omega))
  refine ⟨c, (c' + 1) * max zMod_274 hQuantitativePowBound, by omega, ?_⟩
  intro w m ℓ sc sc₁ g Lp hcmImpl hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ hClog hCoeffMemExpBound_2 hPowEqLeMulOfOneLeRight finProdFinEquivInProof_8 hAlgebraMapEqBy_16 hLogBound_41 hMem_24 hContinuousEqContinuousConst hη
    vr j₀ wd M a hVrEqExp htop hT
  obtain ⟨hFinProdFinEquiv_7, -, hFinProdFinEquiv_6, -⟩ := finProdFinEquivInProof_8
  have hZModIdentity_20 : 1 ≤ m := le_trans hCoefficientNormEqMulPos hcmImpl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hZModIdentity_20
  have hmcImpl : (m : ℝ) ^ c' ≤ (m : ℝ) ^ ((c' + 1) * max zMod_274 hQuantitativePowBound) := pow_le_pow_right₀ hm1 hAlgebraMapEqBy_8
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have invLeInv : ParWidthFactorialBoundTestData c' sc g := ParWidthFactorialBoundTestData.mono hAlgebraMapEqBy_8 hFinProdFinEquiv_7
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans invLeInv.2.2.2.1
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hmono : ∀ y x : ℝ, 0 ≤ x → y * (g.β * sc.T) ^ ((c' + 1) * max zMod_274 hQuantitativePowBound) ≤ x →
      y * (g.β * sc.T) ^ c' ≤ x := by
    intro y x hx hyx
    rcases le_or_gt y 0 with hy | hy
    · nlinarith [pow_nonneg (le_trans zero_le_one hBaseIdentity_4) c']
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBaseIdentity_4 hAlgebraMapEqBy_8) hy.le).trans hyx
  have hMultisetIdentity : c' ≤ m := hAlgebraMapEqBy_8.trans hcmImpl
  have existsCongr : g.η ≤ ((m : ℝ) ^ c')⁻¹ := hη.trans (inv_anti₀ (by positivity) hmcImpl)
  have hPowIdentity_348 : (m : ℝ) ^ c' ≤ vr := hmcImpl.trans hVrEqExp
  have hT' : (m : ℝ) ^ c' ≤ sc.T := hmcImpl.trans hT
  obtain ⟨h, k, S, G, subfieldInvFun, frameInProof_2, hτ, he, hFrame_80, hFrame_78⟩ :=
    hAddLeFoldl m ℓ sc g Lp hMultisetIdentity hℓ hn hPowEqLeMulOfOneLeRight invLeInv hLogBound_41 hMem_24 hContinuousEqContinuousConst existsCongr hPowIdentity_348 htop hT'
  change MGeLogTopLeData (max zMod_274 hQuantitativePowBound) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd at subfieldInvFun
  have hS1 : (1 : ℝ) ≤ S := subfieldInvFun.oneLeS_2
  have hSK : S ^ max zMod_274 hQuantitativePowBound ≤ sc.T ^ ((c' + 1) * max zMod_274 hQuantitativePowBound) := by
    calc S ^ max zMod_274 hQuantitativePowBound ≤ (S ^ 3) ^ max zMod_274 hQuantitativePowBound :=
          pow_le_pow_left₀ (by linarith) (le_self_pow₀ hS1 (by norm_num)) _
      _ ≤ ((m : ℝ) ^ c') ^ max zMod_274 hQuantitativePowBound := pow_le_pow_left₀ (by positivity) frameInProof_2 _
      _ = (m : ℝ) ^ (c' * max zMod_274 hQuantitativePowBound) := by rw [← pow_mul]
      _ ≤ (m : ℝ) ^ ((c' + 1) * max zMod_274 hQuantitativePowBound) := pow_le_pow_right₀ hm1 (Nat.mul_le_mul_right _ (by omega))
      _ ≤ sc.T := hT
      _ ≤ sc.T ^ ((c' + 1) * max zMod_274 hQuantitativePowBound) := le_self_pow₀ coefficientNormInProof hCoefficientNormEqMulPos.ne'
  have hIsLocalizationIdentity_5 : w.AlgebraMapCondition_7 (max zMod_274 hQuantitativePowBound) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd :=
    ⟨subfieldInvFun, PairMemDomUpperData.SubalgebraIdealCondition.mono w (inv_anti₀ (pow_pos (by linarith) _) hSK) hFinProdFinEquiv_6, hAlgebraMapEqBy_16⟩
  have conjInProof_37 := hIsLocalizationIdentity_5.mono hIdealIdentity_9 (le_max_left _ _)
  have hMonoIdentity_26 := hIsLocalizationIdentity_5.mono hHbasisApplyFinrankBound (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := invLeInv.2.2.2.2.2.2.1
  have ecInProof_3 : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := hPowEqLeMulOfOneLeRight.trans_eq (congrArg (fun t => 4 * t) hlo)
  have realInProof_44 := subfieldInvFun.powLeM
  have hm2Impl : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) realInProof_44
    exact_mod_cast this
  have hWLeD := subfieldInvFun.wdPos
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) realInProof_44
  have hBMembershipEqLtOfLtOfLe : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have hMPos : 0 < (m : ℝ) * wd := by positivity
  have hj := MGeLogTopLeData.expPos_3 g Lp
  have hByIdentity_37 := subfieldInvFun.hLe_8
  have hc2Impl : 2 ≤ c := by omega
  have hMemPi : ContDiffTsupportCondition (1 / 20) (ioiInProof_2 (200 * ℓ) (1 / 20)) :=
    unfoldCeilPosGt (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η) := by
    have := subfieldInvFun.top_le; linarith
  obtain ⟨iA, tA, hE⟩ := logInProof_52 (A := 2 ^ h) (m := m) (j₀ := g.expInProof_8 Lp)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) hMemPi g Nat.one_le_two_pow hm2Impl hj subfieldInvFun.expLeMul_2
    subfieldInvFun.mulLePow_25 subfieldInvFun.expBound_40 hK subfieldInvFun.hLe_3
  have hWittVectorGt : ExpCondition_4 g Lp m h ℓ wd iA tA := hE
  have hEqInProof_38 := subfieldInvFun.powGtExp hWittVectorGt.1
  set A := 2 ^ h with hAEqAdd
  set rr : ℕ → ℝ := fun α => g.β * Real.exp (tA α * g.η) / ((m : ℝ) ^ 2 * wd) with hrrImpl
  simp only [M, a]
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans hByIdentity_37 (le_self_pow₀ (by linarith) (by omega))
  have hsr : ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 = ∑ α : Fin A, (A : ℝ) * rr α :=
    (finProdFinEquivEqSum (fun p => rr p.1)).trans (by simp)
  have hcard : ((A * A : ℕ) : ℝ) = ∑ _α : Fin A, (A : ℝ) := by simp
  refine ⟨A * A, fun x => rr (finProdFinEquiv.symm x).1, fun x => (towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x => iA (finProdFinEquiv.symm x).1, fun x => tA (finProdFinEquiv.symm x).1,
    fun x => depthInProof_8 m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, logInProof_51 m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAEqAdd]; positivity
  · exact subfieldInvFun.powBoundInProof_219.trans (frameInProof_2.trans hmcImpl)
  · have hk := (logBound_124 hEqInProof_38).1
    have differentiableOnEqExp := subfieldInvFun.logLePow_13 hc2Impl
    have hlm : 0 < Real.log m := Real.log_pos (by linarith)
    calc (m : ℝ) / ℓ ^ c ≤ m / (2000 * Real.log m) :=
          div_le_div_of_nonneg_left hmpos.le (by positivity) differentiableOnEqExp
      _ ≤ logInProof_51 m := hk
  · exact (logBound_124 hEqInProof_38).2
  · intro x
    obtain ⟨hr1, hr2Impl⟩ := hEqInProof_38.submoduleIffSub _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, hr2Impl, ?_, hEqInProof_38.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [towerConstantsIdentity hEqInProof_38 (finProdFinEquiv.symm x).1.isLt]
    exact mulBoundInProof_17 hEqInProof_38 _ (finProdFinEquiv.symm x).2.isLt
  · intro x
    exact hEqInProof_38.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · intro x i h1 h2
    exact oneIdentity_52 hEqInProof_38 (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := hEqInProof_38.tiles _ (finProdFinEquiv.symm x).1.isLt
    show depthInProof_3 g Lp m A k wd (rr (finProdFinEquiv.symm x).1) (tA (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold depthInProof_3
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := hWittVectorGt.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := expBound_25 g
    have hMaxEqLeTrans_5 : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left hMaxEqLeTrans_5 hMPos.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right hMaxEqLeTrans_5 hMPos.le
      linarith
  · intro x
    exact measurableDepth hEqInProof_38 _ _
  · intro x μ hμ
    have hμ' : g.expInProof_8 Lp ≤ μ := hμ
    obtain ⟨h1, h2⟩ := depthNonneg_2 hEqInProof_38 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hMPos.le hc1) hμp.le
  · intro x μ μ' hμ hμμ'
    exact depthBound_2 hEqInProof_38 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ μ' hμ hμμ'
    exact depthBound hEqInProof_38 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ hμ hμ'
    exact depthLeTowerConstants hEqInProof_38 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμ'
  · intro μ hμ
    have hμ' : 2 * g.expInProof_8 Lp ≤ μ := hμ
    constructor
    · have key : ∀ α : Fin A, (A : ℝ) * rr α * logInProof_51 m * regularizedInv (μ / wd) - 200 * A ≤
          ∑ a : Fin A, rr α * depthInProof_8 m A wd (rr α) a (rr α * μ) := by
        intro α
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => depthInProof_8 m A wd (rr α) a (rr α * μ))]
        have h1 := logLeRange hEqInProof_38 α.isLt hμ'
        obtain ⟨hr1, hr2Impl⟩ := hEqInProof_38.submoduleIffSub _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right hr2Impl (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * logInProof_51 m * regularizedInv (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * logInProof_51 m * regularizedInv (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * logInProof_51 m * regularizedInv (μ / wd) - ((A * A : ℕ) : ℝ) * ℓ ^ c
          ≤ ∑ α : Fin A, ((A : ℝ) * rr α * logInProof_51 m * regularizedInv (μ / wd) - 200 * A) := by
            rw [hsr, hcard, e1, e2, Finset.sum_sub_distrib]
            exact sub_le_sub le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hA0Impl])
        _ ≤ ∑ α : Fin A, ∑ a : Fin A, rr α * depthInProof_8 m A wd (rr α) a (rr α * μ) :=
            Finset.sum_le_sum fun α _ => key α
        _ = ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * depthInProof_8 m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (rr (finProdFinEquiv.symm x).1 * μ) :=
            (finProdFinEquivEqSum (fun p => rr p.1 * depthInProof_8 m A wd (rr p.1) p.2 (rr p.1 * μ))).symm
    · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * (towerConstants_2 hEqInProof_38 α a α.isLt).rangeIndicator (rr α * μ) ≤
          (A : ℝ) * rr α * logInProof_51 m * regularizedInv (μ / wd) + 200 * A := by
        intro α
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => (towerConstants_2 hEqInProof_38 α a α.isLt).rangeIndicator (rr α * μ))]
        have h1 := rangeLeLog_3 hEqInProof_38 α.isLt hμ'
        obtain ⟨hr1, hr2Impl⟩ := hEqInProof_38.submoduleIffSub _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right hr2Impl (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * logInProof_51 m * regularizedInv (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * logInProof_51 m * regularizedInv (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * (towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).rangeIndicator (rr (finProdFinEquiv.symm x).1 * μ)
          = ∑ α : Fin A, ∑ a : Fin A, rr α * (towerConstants_2 hEqInProof_38 α a α.isLt).rangeIndicator (rr α * μ) :=
            finProdFinEquivEqSum (fun p => rr p.1 * (towerConstants_2 hEqInProof_38 p.1 p.2 p.1.isLt).rangeIndicator (rr p.1 * μ))
        _ ≤ ∑ α : Fin A, ((A : ℝ) * rr α * logInProof_51 m * regularizedInv (μ / wd) + 200 * A) :=
            Finset.sum_le_sum fun α _ => key α
        _ ≤ (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * logInProof_51 m * regularizedInv (μ / wd) + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
            rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
            exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hA0Impl])
  · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * ((towerConstants_2 hEqInProof_38 α a α.isLt).n : ℝ) ≤
        4 * ((A : ℝ) * rr α) * logInProof_51 m + 200 * A := by
      intro α
      rw [← Finset.mul_sum]
      have hn' : ∀ a : Fin A, ((towerConstants_2 hEqInProof_38 α a α.isLt).n : ℝ) = mGeLog m A k a := fun a => by
        rw [towerConstantsIdentity hEqInProof_38]
      simp only [hn']
      rw [Fin.sum_univ_eq_sum_range (fun a => (mGeLog m A k a : ℝ))]
      have h1 := rangeLeLog_4 hEqInProof_38
      obtain ⟨hr1, hr2Impl⟩ := hEqInProof_38.submoduleIffSub _ α.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
      have h3 := mul_le_mul_of_nonneg_right hr2Impl (by linarith : (0 : ℝ) ≤ 100 * A)
      linarith only [h2, h3]
    have e1 : 4 * (∑ α : Fin A, (A : ℝ) * rr α) * logInProof_51 m =
        ∑ α : Fin A, 4 * ((A : ℝ) * rr α) * logInProof_51 m := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
    calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * ((towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n : ℝ)
        = ∑ α : Fin A, ∑ a : Fin A, rr α * ((towerConstants_2 hEqInProof_38 α a α.isLt).n : ℝ) :=
          finProdFinEquivEqSum (fun p => rr p.1 * ((towerConstants_2 hEqInProof_38 p.1 p.2 p.1.isLt).n : ℝ))
      _ ≤ ∑ α : Fin A, (4 * ((A : ℝ) * rr α) * logInProof_51 m + 200 * A) :=
          Finset.sum_le_sum fun α _ => key α
      _ ≤ 4 * (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * logInProof_51 m + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
          rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hA0Impl])
  · intro hOrd hBBound_13 powIdentityMembership _ algebraMapIffMul coeffInProof_55 hLogLeZ_3 hgq adjoinMembership_3 JB
    have hValuationEqValuationLeOneIff_2 := hmono _ _ (Nat.cast_nonneg _) coeffInProof_55
    have honeImpl := subfieldInvFun.oneLePow_6
    have hLeMaxLeftIdentity := powBoundInProof_197 hByIdentity_37 (le_max_left zMod_274 hQuantitativePowBound) hκ hc
    have hLeMaxRightIdentity_15 := powBoundInProof_197 hByIdentity_37 (le_max_right zMod_274 hQuantitativePowBound) hκ hc
    constructor
    · have hbig : ∀ x : Fin (A * A), LogCondition zMod_274 sc.ω m ℓ S wd 1 (algebraMapIffMul (towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) := by
        intro x
        obtain ⟨h1, h2, -⟩ := hgq x
        refine (hFrame_78 _ (by exact_mod_cast hmono _ _ (by positivity) h1) ?_).mono (le_max_left _ _) honeImpl
        have h2' : ((algebraMapIffMul (towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) ≤ powIdentityMembership := by exact_mod_cast h2
        exact (Real.log_le_log (by positivity) h2').trans hLogLeZ_3
      have hexpImpl : ∀ x : Fin (A * A), Real.exp ((200 * ℓ) ^ (zMod_274 + 3)) ≤ ((algebraMapIffMul (towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) := by
        intro x
        obtain ⟨-, -, h3⟩ := hgq x
        have : (200 * ℓ) ^ (zMod_274 + 3) ≤ ℓ ^ c := by
          have := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (zMod_274 + 3); linarith
        push_cast
        exact (Real.exp_le_exp.2 this).trans h3
      have hDepPos_3 : ∀ x x' : Fin (A * A), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm x').2 →
          algebraMapIffMul (towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 = algebraMapIffMul (towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x').1 (finProdFinEquiv.symm x').2 (finProdFinEquiv.symm x').1.isLt).n + 1 := by
        intro x x' hxx'
        rw [towerConstantsIdentity hEqInProof_38, towerConstantsIdentity hEqInProof_38, hxx']
      have hPa := absoluteValueInProof_13 w sc.ω hOrd g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA tA finProdFinEquiv.symm
        (fun x => algebraMapIffMul (towerConstants_2 hEqInProof_38 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) conjInProof_37 hWittVectorGt hω₁ hn₁ (hClog.trans hlo) (by rw [hCoeffMemExpBound_2]; exact ecInProof_3)
        (by rw [hT₁]; exact frameInProof_2.trans hT') (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he) hbig hexpImpl hDepPos_3 adjoinMembership_3
      intro X hX
      refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (w := w) (hPa X hX) (frameInProof_2.trans hmcImpl) ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← hEqInProof_38.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        calc ((A * A : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (zMod_274 + 3)
            = ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ (zMod_274 + 3)) := by ring
          _ ≤ ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * ℓ ^ c :=
            mul_le_mul_of_nonneg_left hLeMaxLeftIdentity (mul_nonneg (Nat.cast_nonneg _) hBMembershipEqLtOfLtOfLe.le)
    · have hbig := (hFrame_80 powIdentityMembership hValuationEqValuationLeOneIff_2 hLogLeZ_3).mono (le_max_right _ _) honeImpl
      have hPb := logHeightInProof_8 w sc.ω hBBound_13 g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA tA rr hEqInProof_38 finProdFinEquiv.symm powIdentityMembership hMonoIdentity_26 hWittVectorGt
        rfl hn hlo ecInProof_3 (frameInProof_2.trans hT') hτ he hbig JB
      intro X hX
      refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (w := w) (hPb X hX) (frameInProof_2.trans hmcImpl) ?_ le_rfl
      rw [Fintype.card_fin]
      have hClosedBallMembership : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      have hp0 := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (hQuantitativePowBound + 3)
      calc ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (200 * ℓ) ^ (hQuantitativePowBound + 3)
          ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (4 * (200 * ℓ) ^ (hQuantitativePowBound + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) hClosedBallMembership
        _ ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * ℓ ^ c := mul_le_mul_of_nonneg_left hLeMaxRightIdentity_15 hClosedBallMembership

end ZeroFreeHalfPlane.Field.QuantitativeImpl
