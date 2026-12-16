module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroLogCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.ResidueConePoints.PrimewiseSpans.ConjDist
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.TowerConstants.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.PrimeFamilies.HiLtTwoLe
public import P.GaloisPrimeEstimates.PrimeFamilies.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

private theorem sqrtLeMul {c : ℕ} {T lam lo hi S : ℝ} (hD : HiLtInvRpowTheory.DataImpl c T lam lo hi S) :
    3 * (Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S) ≤ 1 / (2 * T) := by
  have hT := hD.containsSpecialLinear
  have hT0Impl : 0 < T := by linarith
  have hA : 0 < 100 * T ^ 2 := by positivity
  have h1 : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ hA hD.powLeS_4
  have hu : (100 * T ^ 2)⁻¹ = 1 / 100 * T⁻¹ ^ 2 := by ring
  have hvImpl : 1 / (2 * T) = 1 / 2 * T⁻¹ := by ring
  have hi0Impl : 0 < T⁻¹ := inv_pos.2 hT0Impl
  have hi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [hu] at h1 ⊢
  have hsq : Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ 3 / 20 * T⁻¹ := by
    calc Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ Real.sqrt ((3 / 20 * T⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [h1, sq_nonneg T⁻¹])
      _ = 3 / 20 * T⁻¹ := Real.sqrt_sq (by positivity)
  rw [hvImpl]
  nlinarith [hsq, h1, hi0Impl, hi1]

set_option maxHeartbeats 800000 in
theorem lamNon (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : NeZeroLogCondition L) :
    AlgebraMapLamCondition L := by
  obtain ⟨cW, hW⟩ := h
  refine ⟨HiLtInvRpowTheory.eeInProof (cW + 4), ?_⟩
  intro w β T hT hcTImpl n j lam lo hi Y Y₀ ω q _ hLogBound_39 hjn hlam hlo hlh hhi hwi intermediateFieldAdjoin_53 hLogBound_41 hΛ hYDvdQ hLogLePow_13
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (cW + 4 + 1) := ⟨_, rfl⟩
  have hNeInProof : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.expLeAdd
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := hNeInProof
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hc0 : HiLtInvRpowTheory.eeInProof (cW + 4) ≠ 0 := by have := HiLtInvRpowTheory.oneBound_80 (cW + 4); omega
  have hLamEqLeSelfPow : T ≤ lam := (le_self_pow₀ coefficientNormInProof hc0).trans hlam
  have hLamLeOne : (1 : ℝ) ≤ lam := by linarith
  have hLamIdentity_10 : lam ≤ lam ^ HiLtInvRpowTheory.eeInProof (cW + 4) := le_self_pow₀ hLamLeOne hc0
  have hLamEqOneLePow : (1 : ℝ) ≤ lam ^ HiLtInvRpowTheory.eeInProof (cW + 4) := one_le_pow₀ hLamLeOne
  have hHq_4 := (hwi P₀ hP₀).1
  have hHq_3 := (hwi P₀ hP₀).2
  have hPowEqPowPos : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.naturalInProof P₀ hP₀
    linarith
  have hExpEqBy_36 : Y ≤ Real.exp T := by
    rw [← Real.exp_log hPowEqPowPos]; exact Real.exp_le_exp.2 hLogBound_41
  have hD : HiLtInvRpowTheory.DataImpl (cW + 4) T lam lo hi S := ⟨hT, hlam, hlo, hlh, hhi, by linarith, hS⟩
  have hCastPosIdentity : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have logInProof_150 : Real.log q ≤ T := (Real.log_le_iff_le_exp hCastPosIdentity).2 hLogLePow_13
  have hSqrtBound_2 : 0 ≤ Y ^ n := pow_nonneg hPowEqPowPos.le n
  have hSumMemRange : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have naturalInProof_40 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have hPosOfMulPosRightIdentity : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos hPosOfMulPosRightIdentity n) ?_) logInProof_150
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := hSumMemRange P hP
      _ ≤ Y ^ n * lam ^ HiLtInvRpowTheory.eeInProof (cW + 4) := le_mul_of_one_le_right hSqrtBound_2 hLamEqOneLePow
      _ ≤ q := hYDvdQ
  have hS0 : 0 < S := by linarith [hD.oneLeS]
  have hTT : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hTleImpl : T ≤ 100 * T ^ 2 := by nlinarith
  have hmarkedImpl : (100 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hcard : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := PairMemDomUpperData.cardLeAlgebraMap w
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := le_trans (Nat.cast_nonneg _) hcard
  have hAlgebraMapEqLogBound : w.algebraMapInProof ^ 10 ≤ S := by
    calc w.algebraMapInProof ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ hAlgebraMapNonneg hcTImpl 10
      _ = (T ^ 2) ^ 5 := by ring
      _ ≤ (100 * T ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by nlinarith) 5
      _ ≤ (100 * T ^ 2) ^ (cW + 4 + 1) := pow_le_pow_right₀ hTT (by omega)
      _ = S := hS.symm
  have hIn : w.subalgebraInProof ω := intermediateFieldAdjoin_53.2.1
  have hreg : w.UltrafilterFilterAtTopUniformOnData ω S ((hi * S) ^ 50) :=
    ⟨⟨by nlinarith [hD.powLeS_4], hD.powBoundInProof_247, hD.logLeS_2, hD.powLeLam_2.trans hΛ⟩, hIn, hAlgebraMapEqLogBound⟩
  have hst : MeasurableConditionCardCondition ω S n (fun (_ : Nat.Primes) (_ : Unit) => elimEqMatrix j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => measurableConditionCone hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.oneLeS,
      fun P hP => (naturalInProof_40 P hP).trans hD.tLeS⟩
    have h1 : ((elimEqMatrix j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast oneBound_49 j _ m μ
    linarith [hD.oneLeS]
  have elimSym_2 : w.MatrixPosCardBitsData ω S n (fun _ : Unit => q) := fun _ => ⟨by
    calc (Fintype.card w.D : ℝ) * Real.log q ≤ T * T :=
          mul_le_mul (hcard.trans hcTImpl) logInProof_150 (Real.log_natCast_nonneg q) (by linarith)
      _ = T ^ 2 := by ring
      _ ≤ 100 * T ^ 2 := by linarith [sq_nonneg T]
      _ ≤ S := hD.powLeS_4, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ HiLtInvRpowTheory.eeInProof (cW + 4) := mul_le_mul (hSumMemRange P hP) hD.powLeLam_3 (by positivity) hSqrtBound_2
      _ ≤ q := hYDvdQ⟩
  have isPreconnectedInProof_12 : (100 * T ^ 2) ^ cW ≤ (100 * T ^ 2) ^ (cW + 4) := pow_le_pow_right₀ hTT (by omega)
  have hPowEqPowLePowRight_19 : (hi * S) ^ cW ≤ (hi * S) ^ (cW + 4) := pow_le_pow_right₀ hD.oneLeMul_2 (by omega)
  have hHiNonneg : 0 ≤ hi := by linarith [hD.oneLeHi]
  have unitInProof_2 : w.SrcCompatAevalIffTgtData ω S n (fun (_ : Nat.Primes) (_ : Unit) => elimEqMatrix j (Set.Ioc lo hi)) β (fun _ => q)
      (hi * (100 * T ^ 2) ^ cW) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => elimEqMatrix 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact valueEqZero_182 _
      rw [hz]
      intro X _
      exact (w.isRatExt ω hS0.le n _).mono (mul_nonneg hHiNonneg (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ HiLtInvRpowTheory.eeInProof (cW + 4))⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ coefficientNormInProof)
      have hLtOfLtOfLeIdentity_15 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have hHq_2 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (intermediateFieldAdjoin_53.1 P₀ hP₀).1
      have hHq : (Y₀ : ℝ) ≤ Y := by linarith
      have hLamEqBy_21 : lam ^ HiLtInvRpowTheory.eeInProof (cW + 4) ≤ 2 * Y₀ := by
        nlinarith [(intermediateFieldAdjoin_53.1 P₀ hP₀).2, mul_le_of_le_one_right hLtOfLtOfLeIdentity_15 hinv]
      have hSc : (S ^ (cW + 4))⁻¹ ≤ (S ^ cW)⁻¹ :=
        inv_anti₀ (pow_pos hS0 _) (pow_le_pow_right₀ hD.oneLeS    (by omega))
      have consValFinOne : w.SubalgebraIdealCondition ω Y₀ (S ^ cW)⁻¹ := PairMemDomUpperData.SubalgebraIdealCondition.mono w (hD.powBoundInProof_227.trans hSc) intermediateFieldAdjoin_53
      have hLogIdentity_3 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T ^ 2 :=  by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2 : ℝ)     * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) hPowEqPowPos.ne'] at e
          linarith [Real.log_two_lt_d9]
        have hAlgebraMapNeZero : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) := mul_le_mul hLogBound_39 hl hAlgebraMapNeZero (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have hValuationIdentity_5 : (hi * S) ^ (cW + 4) ≤ Y₀ := by linarith [hD.powLeLam_5]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ (cW + 4) ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ hLtOfLtOfLeIdentity_15 hHq n) hD.powLeLam_6
          (pow_nonneg (by linarith [hD.oneLeMul_2]) _) hSqrtBound_2).trans hYDvdQ
      have hq'' : (Y₀ : ℝ) ^ n * (hi * S) ^ cW ≤ q :=
        (mul_le_mul_of_nonneg_left hPowEqPowLePowRight_19 (pow_nonneg hLtOfLtOfLeIdentity_15 n)).trans hq'
      have hr1 : 1 ≤ S * hi / lo := by
        rw [le_div_iff₀ hD.valuePos_9, one_mul]
        exact hlh.le.trans (le_mul_of_one_le_left hHiNonneg hD.oneLeS)
      have infinitePlaceInProof_41 : (S * hi / lo) ^ cW ≤ lo :=
        (pow_le_pow_right₀ hr1 (by omega)).trans hD.powLeExp_6
      have hExpEqExpLeExp_6 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := hLogLePow_13.trans (Real.exp_le_exp.2 hTleImpl)
      exact hW w ω β S ((hi * S) ^ 50) (100 * T ^ 2) lo hi Y₀      n j q hreg (hcTImpl.trans hTleImpl) hmarkedImpl
        (isPreconnectedInProof_12.trans hD.powLeS_2) consValFinOne hLogIdentity_3 hj hjn hD.oneBound_42 infinitePlaceInProof_41 hlh (hPowEqPowLePowRight_19.trans hValuationIdentity_5)
        (hPowEqPowLePowRight_19.trans (hD.powLeLam_6.trans hΛ)) hq'' hExpEqExpLeExp_6
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos hTT
  have hB : hi * (100 * T ^ 2) ^ cW ≤ (hi * S) ^ 50 :=
    (mul_le_mul_of_nonneg_left isPreconnectedInProof_12 hHiNonneg).trans hD.powBoundInProof_216
  have hswapInProof := unitInProof_2.exit hreg hst elimSym_2 hB (by positivity) he1
  have submoduleZMod_124 : ∀ X : MixedSampleSpace → expIdentity w.D q, IsUniformLocal X → ∀ P ∈ ω.S, ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.DigitsCondition P n (rankLeMinpoly S) E (w.submoduleInProof_5 β X) := by
    intro X hX P hP
    have hSp : P ∈ w.submoduleAddSubmonoid := hIn (Finset.mem_coe.2 hP)
    obtain ⟨E, hE⟩ := w.zModLePow hSp (n := n) (β := β) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (elimSym_2 ()).2 P hP
    have hValueNonneg_28 : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have hPowEqPowPos_4 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold rankLeMinpoly
    rw [inv_pow, div_le_iff₀ hCastPosIdentity]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ hValueNonneg_28.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hPowEqPowPos_4 hValueNonneg_28.le]) (inv_nonneg.2 hValueNonneg_28.le)
  obtain ⟨ζ⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.unfoldEqv (measurableConditionCone hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => oneBound_49 j _ i μ) (S := T) naturalInProof_40 hD.cardLePow_2 hD.powBoundInProof_236 submoduleZMod_124 hswapInProof
  have hErrBound := sqrtLeMul hD
  have realInProof_51 := hD.powLeS0
  have hT0Impl : 0 < T := by linarith
  have e2 : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 hT0Impl.le
  have carrierInProof_15 : hi * (100 * T ^ 2) ^ cW + S ^ 30 ≤ lam * T ^ HiLtInvRpowTheory.eeInProof (cW + 4) := by
    nlinarith [hD.exceptionalLeLogHeight, mul_le_mul_of_nonneg_left isPreconnectedInProof_12 hHiNonneg]
  obtain ⟨ζ', -⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w ζ hD.sqrtBound_4 carrierInProof_15
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
