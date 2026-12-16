module
public import P.BoxTileEstimates.SaturatedSystems.ArtinLSeriesFullCondition
import P.ResidueBoxFamilies.FamilyOperations.ExistsLogExp
import P.BoxTileEstimates.SaturatedSystems.LogBound
import P.BoxTileEstimates.SaturatedSystems.LogFam
import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp
import P.BoxTileEstimates.SaturatedSystems.RationalPointFromBlocks
import P.BoxTileEstimates.SaturatedSystems.PowBound
import P.BoxTileEstimates.SaturatedSystems.SysOnePoint
import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
import P.GaloisPrimeEstimates.ScaleParameters.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem nLePow {Θ : ℝ} (hΘ : 2 ≤ Θ) (x : ℕ) : (x : ℝ) ≤ Θ ^ x :=
  calc (x : ℝ) ≤ 2 ^ x := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ Θ ^ x := pow_le_pow_left₀ (by norm_num) hΘ x

private theorem powBoundInProof_1700 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 ≤ Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    Θ ^ ((c : ℝ) * x) ≤ T ^ x := by
  rw [Real.rpow_mul hΘ, Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg hΘ c) h hx

private theorem powBoundInProof_391 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 < Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    T ^ (-x) ≤ Θ ^ (-((c : ℝ) * x)) := by
  have hT : 0 ≤ T := (pow_pos hΘ c).le.trans h
  rw [Real.rpow_neg hT, Real.rpow_neg hΘ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hΘ _) (powBoundInProof_1700 hΘ.le h hx)

private theorem monoInProof_27 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : ArithmeticSearchHeightsCondition sc τ' y yp e) (he : e ≤ e') : ArithmeticSearchHeightsCondition sc τ' y yp e' := by
  intro X hX
  exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (h X hX) he fun P _ hP E hE hEX => (hP E hE hEX).trans he

theorem logBoundHdropHyp (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ArtinLSeriesFullCondition := by
  obtain ⟨hRpowLeRpowOfExponentLe_9, hValuationIff_3⟩ := existsLogExp_4 hTS
  obtain ⟨hLogBoundHdropHyp, hMaxEqMax'Mem⟩ := logBound_13 hdropHyp
  obtain ⟨hRpowLeRpowOfExponentLe_10, hHQQ_6⟩ := existsLogExp
  refine ⟨hRpowLeRpowOfExponentLe_9 + hLogBoundHdropHyp + hRpowLeRpowOfExponentLe_10, fun ce hce A => ?_⟩
  obtain ⟨C, isAdicCompleteIdeal, hq⟩ := hValuationIff_3 ce (by omega) (A + 1)
  obtain ⟨c₂, hmo⟩ := hMaxEqMax'Mem ce (isAdicCompleteIdeal + 1)
  set s : ℕ := isAdicCompleteIdeal + c₂ + hRpowLeRpowOfExponentLe_10 + 20 * ce + 729 * A + 20000 with hs
  refine ⟨C, 1000000 * s * s, ?_⟩
  intro w sc g hR hWEqPolynomial hG hByIdentity hPowEqPowLePowRight he Θ r m k hm1 hmkImpl hrn realInProof_61 hΘ hPowBound_3 logInProof_151 hβ hη ϖ i₀ hi₀ hLeTransIdentity_34 hϖ f hf hft
  set c : ℕ := 1000000 * s * s with hc
  have hs1 : 1 ≤ s := by omega
  have hAddIdentity_453 : 10000 + 20 * ce ≤ s := by omega
  have hscImpl : 1000000 * s ≤ c := Nat.le_mul_of_pos_right _ hs1
  have hss : s * s ≤ c := by
    rw [hc, mul_assoc]
    exact Nat.le_mul_of_pos_left (s * s) (by norm_num)
  have hcs : s ≤ c := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) hscImpl
  have hcqImpl : (isAdicCompleteIdeal + c₂ + 9) * isAdicCompleteIdeal ≤ c := le_trans (Nat.mul_le_mul (by omega) (by omega)) hss
  have hbig : ∀ a : ℕ, a ≤ s → a * 1000000 ≤ c := fun a ha =>
    le_trans (Nat.mul_le_mul_right _ ha) (by rw [mul_comm]; exact hscImpl)
  have hCardEqBy_7 : ∀ a : ℕ, a ≤ s → 1000 * a ≤ c := fun a ha =>
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left a (by norm_num : 1000 ≤ 1000000)) (hbig a ha)
  have hle : ∀ a : ℕ, a ≤ s → a ≤ c := fun a ha => le_trans ha hcs
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by omega : 0 < s) hcs)
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hpowImpl : ∀ a : ℕ, a ≤ c → Θ ^ a ≤ sc.T := fun a ha => (pow_le_pow_right₀ hOneStrictBound_2 ha).trans hPowBound_3
  have oneLeExpExp : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro a ha
    calc Θ ^ a = Θ ^ ((a : ℕ) : ℝ) := (Real.rpow_natCast Θ a).symm
      _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := by
          refine Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 ?_
          have : (1000 * a : ℕ) ≤ (c : ℕ) := ha
          have h' : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast this
          push_cast at h'
          linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := powBoundInProof_1700 hFrameIdentity_4.le hPowBound_3 (by norm_num)
  have hPowEqLeTrans : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have hMulEqMulLeMulOfNonnegRight_2 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ hFrameIdentity_4.le
  have hTBound_3 : 5 * Θ + 4 ≤ Θ ^ 2 := by rw [sq]; linarith
  have hAddBound_15 : 1 ≤ g.β := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
    exact h1.trans hWEqPolynomial.2.2.1
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : 1 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have hPowEqPowLePowRight_56 : ∀ a : ℕ, a ≤ c → sc.G ^ a ≤ sc.ω.Λ := fun a ha => (pow_le_pow_right₀ hG1Impl ha).trans hPowEqPowLePowRight
  have hPowEqPowLePowRight_21 : ∀ a : ℕ, a ≤ c → (g.β * sc.T) ^ a ≤ sc.G := fun a ha => (pow_le_pow_right₀ hBaseIdentity_4 ha).trans hG
  have hMLeR_2 : m ≤ r := by omega
  have hrR : (r : ℝ) = m + k := by exact_mod_cast hmkImpl.symm
  obtain ⟨q, q', N₁, R, iq, hRpowLeRpowOfExponentLe_8, iN, J, IsWeightedHomogeneousSingleCondition_2, hN₁, hRpowLeRpowOfExponentLe_7, realInProof_54, hlq, hSubalgebraEqBy_5, hTraceIdentity, hR1, hR2Impl⟩ :=
    hmo c (hle _ (by omega)) w sc g (ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono (by omega) hR) hWEqPolynomial hG hByIdentity hPowEqPowLePowRight he Θ r m k hm1 hmkImpl hrn realInProof_61 hΘ hPowBound_3 logInProof_151 hβ
      hη ϖ i₀ ⌈C * Real.log Θ / g.η⌉₊ hi₀ hLeTransIdentity_34 hϖ f hf hft
  haveI := iq
  haveI := hRpowLeRpowOfExponentLe_8
  haveI := iN
  have hCastPosIdentity : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hPosOfNeZeroIdentity_2 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hNpos : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hInjectiveEqBy : (1 : ℝ) ≤ Θ ^ (((isAdicCompleteIdeal + 1 : ℕ) : ℝ) * Θ) := Real.one_le_rpow hOneStrictBound_2 (by positivity)
  have hLeTransIdentity_140 : (N₁ : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) hInjectiveEqBy) hRpowLeRpowOfExponentLe_7
  have hByIdentity_539 : (q' : ℝ) ≤ q := by
    refine le_trans ?_ realInProof_54
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have hr1 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hr1) hExpBound_10
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q := Real.log_nonneg hCastPosIdentity
  have hLogIdentity_15 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) hByIdentity_539
  have hGLeLamIdentity : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (hLeTransIdentity_140.trans hByIdentity_539)
  set Z : ℝ := ((isAdicCompleteIdeal + c₂ + 6 : ℕ) : ℝ) * Θ ^ 3 with hZImpl
  have hPowEqPowNonneg_7 : 0 ≤ Θ ^ 3 := (pow_pos hFrameIdentity_4 3).le
  have hPowEqLeTrans_7 : Θ ^ 3 ≤ Z :=
    le_mul_of_one_le_left hPowEqPowNonneg_7 (by exact_mod_cast (by omega : 1 ≤ isAdicCompleteIdeal + c₂ + 6))
  have hCardEqBy_30 : Z ≤ Θ ^ (isAdicCompleteIdeal + c₂ + 9) := by
    rw [hZImpl, show isAdicCompleteIdeal + c₂ + 9 = (isAdicCompleteIdeal + c₂ + 6) + 3 by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (nLePow (by linarith) _) hPowEqPowNonneg_7
  have hLogEqBy_127 : Real.log q ≤ Z := by
    refine hlq.trans ?_
    rw [hZImpl]
    refine mul_le_mul_of_nonneg_right ?_ hPowEqPowNonneg_7
    push_cast
    linarith
  have hZBound_4 : 100 ≤ Z := by linarith
  have hZT : Z ^ 1000000 ≤ sc.T := by
    calc Z ^ 1000000 ≤ (Θ ^ (isAdicCompleteIdeal + c₂ + 9)) ^ 1000000 := pow_le_pow_left₀ (by linarith) hCardEqBy_30 _
      _ = Θ ^ ((isAdicCompleteIdeal + c₂ + 9) * 1000000) := (pow_mul _ _ _).symm
      _ ≤ sc.T := hpowImpl _ (hbig _ (by omega))
  have hLogEqBy_207 : Real.log q ^ isAdicCompleteIdeal ≤ sc.T := by
    calc Real.log q ^ isAdicCompleteIdeal ≤ (Θ ^ (isAdicCompleteIdeal + c₂ + 9)) ^ isAdicCompleteIdeal := pow_le_pow_left₀ hLogEqLogNonneg_4 (hLogEqBy_127.trans hCardEqBy_30) _
      _ = Θ ^ ((isAdicCompleteIdeal + c₂ + 9) * isAdicCompleteIdeal) := (pow_mul _ _ _).symm
      _ ≤ sc.T := hpowImpl _ hcqImpl
  have hLogIdentity_3 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP := pow_pos hFrameIdentity_4 (isAdicCompleteIdeal + c₂ + 9)
    have h1 : Real.log q + Real.log q' ≤ Θ ^ (isAdicCompleteIdeal + c₂ + 10) := by
      calc Real.log q + Real.log q' ≤ 2 * Θ ^ (isAdicCompleteIdeal + c₂ + 9) := by linarith
        _ ≤ Θ ^ (isAdicCompleteIdeal + c₂ + 9) * Θ := by
          have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ)      ≤ Θ) hP.le
          linarith
        _ = Θ ^ (isAdicCompleteIdeal + c₂ + 10) := (pow_succ _ _).symm
    exact h1.trans (oneLeExpExp _ (hCardEqBy_7 _ (by omega)))
  have hmkT : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (m : ℝ) + k + 4 ≤ Θ ^ 2 := by rw [← hrR]; linarith
    exact this.trans (oneLeExpExp 2 (hCardEqBy_7 _ (by omega)))
  have hMBound_6 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hMLeR_2) realInProof_61
  have hMulEqBy_83 : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (by linarith : (5 * m : ℝ) + 4 ≤ Θ ^ 2).trans (oneLeExpExp 2 (hCardEqBy_7 _ (by omega)))
  have hExpEqExpLeExp : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) hWEqPolynomial.2.1
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (by omega : i₀ ≤ g.K)
    exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
  have hWithZeroIdentity : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hPowBound_72 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ coefficientNormInProof (hle 2 (by omega))).trans hWEqPolynomial.2.2.1
  have effectiveForm_25 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.hValuePos.le hWithZeroIdentity
  have hT2Impl : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.tEqLeSelfPowLe hT0Impl.le
  have hLe_57 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have hMulEqLeSelfPow_4 : g.β * sc.T ≤ sc.G := (le_self_pow₀ hBaseIdentity_4 hc0).trans hG
  have hExpEqMulLeMulOfNonnegLeft_2 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExpEqExpLeExp g.hValuePos.le
  have realInProof_86 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have matroidInProof_2 : (R : ℝ) ≤ sc.G ^ 4 := hR2Impl.trans (pow_le_pow_right₀ hG1Impl (by norm_num))
  have isMaximalInProof_12 : (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 ≤ q := by
    refine le_trans ?_ realInProof_54
    have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) hMLeR_2
    have hm' : (m : ℝ) + 1 ≤ r + 1 := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hMLeR_2
      linarith
    have hA : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h3 hm' (by positivity) (by positivity)
    have hB : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (by positivity) (pow_nonneg hT0Impl.le _)
    calc (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 = (3 ^ m * (m + 1)) * (q' * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * (q' * sc.T ^ 10) := mul_le_mul_of_nonneg_right hA hB
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have hLe := hq w sc g (ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono (by omega) hR) (ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hWEqPolynomial (hle _ (by omega)))
    (hPowEqPowLePowRight_21 isAdicCompleteIdeal (hle _ (by omega))) hByIdentity (hPowEqPowLePowRight_56 isAdicCompleteIdeal (hle _ (by omega))) he Θ r m k hm1 hmkImpl hrn realInProof_61 hΘ (hpowImpl isAdicCompleteIdeal (hle _ (by omega))) logInProof_151 hβ
    hη ϖ i₀ hi₀ hLeTransIdentity_34 hϖ f hf hft q q' N₁ R
    (le_trans (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by push_cast; rw [add_mul, one_mul]; linarith)) hN₁)
    (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by push_cast; rw [add_mul, one_mul]; linarith))
      (by positivity)) hRpowLeRpowOfExponentLe_7)
    realInProof_54 hLogEqBy_207 hSubalgebraEqBy_5 hTraceIdentity hR1 hR2Impl J IsWeightedHomogeneousSingleCondition_2
  have hMonoIdentity_66 := hHQQ_6 w sc g (ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono (by omega) hR) (hPowEqPowLePowRight_21 hRpowLeRpowOfExponentLe_10 (hle _ (by omega))) hByIdentity (hPowEqPowLePowRight_56 hRpowLeRpowOfExponentLe_10 (hle _ (by omega))) Θ r
    m k hm1 hmkImpl hrn realInProof_61 hΘ (hpowImpl hRpowLeRpowOfExponentLe_10 (hle _ (by omega))) logInProof_151 hβ hη ϖ i₀ hLeTransIdentity_34 hϖ f hf hft R hR1 matroidInProof_2 q q' realInProof_54 hLogIdentity_3 hSubalgebraEqBy_5 J
  have toSInProof := (coeffConditionBound hByIdentity hmkT (ArtinLSeries.SomeEqIffExistsFinSuccTheory.measurableConditionRangeIndicator g f hf)
    (ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory.oneBound_39 g f) J isMaximalInProof_12 hLogIdentity_3 hSubalgebraEqBy_5 (hPowEqPowLePowRight_56 100 (hle _ (by omega))) hLe_57 realInProof_86 hR1 matroidInProof_2).1
  have hLogIdentity_338 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hGLeLamIdentity (le_trans (by linarith [Real.log_nonneg hPosOfNeZeroIdentity_2]) hLogIdentity_3)
  have hLogFamIdentity := logFam hByIdentity g (by omega : m ≤ sc.n) hMulEqBy_83 i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ IsWeightedHomogeneousSingleCondition_2 hTraceIdentity
    hLogIdentity_338
  have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg hT0Impl.le _
  have hRpowLeRpowOfExponentLeIdentity : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hByIdentity_154 : ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ (-((A : ℝ) + 10)) := by
    have h1 := powBoundInProof_391 (x := (1 / 3 : ℝ) ^ 6) hFrameIdentity_4 hPowBound_3 (by norm_num)
    unfold ResidueFamilyEstimates.oneInProof
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 ?_)
    have : ((729 * (A + 10) : ℕ) : ℝ) ≤ c := by exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num : 729 ≤ 1000)) (hCardEqBy_7 (A + 10) (by omega))
    push_cast at this
    norm_num
    linarith
  have hu : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos hFrameIdentity_4 _
  have h10Impl : Θ ^ (-((A : ℝ) + 10)) ≤ Θ ^ (-(A : ℝ)) / 10000 := by
    rw [show -((A : ℝ) + 10) = -(A : ℝ) + (-10) by ring, Real.rpow_add hFrameIdentity_4]
    have hZeroLeIdentity_2 : Θ ^ (-10 : ℝ) ≤ 1 / 10000 := by
      rw [Real.rpow_neg hFrameIdentity_4.le]
      have h2 : (10000 : ℝ) ≤ Θ ^ (10 : ℝ) := by
        have h3 : Θ ^ (2 : ℝ) ≤ Θ ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by norm_num)
        rw [Real.rpow_two, sq] at h3
        have h4 : (100 : ℝ) * 100 ≤ Θ * Θ := mul_le_mul hΘ hΘ (by norm_num) hFrameIdentity_4.le
        linarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    calc Θ ^ (-(A : ℝ)) * Θ ^ (-10 : ℝ) ≤ Θ ^ (-(A : ℝ)) * (1 / 10000) := mul_le_mul_of_nonneg_left hZeroLeIdentity_2 hu.le
      _ = Θ ^ (-(A : ℝ)) / 10000 := by ring
  have h1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) / 100 := by
    rw [show -((A + 1 : ℕ) : ℝ) = -(A : ℝ) + (-1) by push_cast; ring, Real.rpow_add hFrameIdentity_4, Real.rpow_neg_one]
    have h1Impl : Θ⁻¹ ≤ 1 / 100 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hΘ
    calc Θ ^ (-(A : ℝ)) * Θ⁻¹ ≤ Θ ^ (-(A : ℝ)) * (1 / 100) := mul_le_mul_of_nonneg_left h1Impl hu.le
      _ = Θ ^ (-(A : ℝ)) / 100 := by ring
  have ho : 10 * ResidueFamilyEstimates.oneInProof sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    have hPowEqPowOne : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := (by rw [pow_one]; linarith : (10 : ℝ) ≤ Θ ^ 1).trans (oneLeExpExp 1 (hCardEqBy_7 _ (by omega)))
    unfold ResidueFamilyEstimates.oneInProof
    calc 10 * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_right hPowEqPowOne (Real.rpow_nonneg hT0Impl.le _)
      _ = sc.T ^ (1 / 1000 + -((1 / 3 : ℝ) ^ 5)) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ sc.T ^ (-(1 / 400 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hOLePow : 1 / sc.T ≤ 10 * ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    have h1Impl : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h1Impl]
    have h2 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith [Real.rpow_nonneg hT0Impl.le (-((1 / 3 : ℝ) ^ 5))]
  have inlInProof_57 : sc.τ ≠ 0 := sc.valuePos_2.ne'
  have hLe_103 : sc.T / sc.τ ≤ g.β * sc.T := by
    have h1Impl : sc.T / sc.τ ≤ sc.T / g.β⁻¹ :=
      div_le_div_of_nonneg_left hT0Impl.le (inv_pos.2 g.hValuePos) hR.1.2
    rw [div_inv_eq_mul] at h1Impl
    linarith
  have hExpEqBy_75 : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log (by linarith : 0 < g.β * sc.T)]
    exact Real.exp_le_exp.2 hβ
  have hExpEqBy_95 : Real.exp Θ ≤ Θ ^ (((isAdicCompleteIdeal + 1 : ℕ) : ℝ) * Θ) := by
    rw [Real.rpow_def_of_pos hFrameIdentity_4]
    apply Real.exp_le_exp.2
    have hl : 1 ≤ Real.log Θ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hc1 : (1 : ℝ) ≤ ((isAdicCompleteIdeal + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ isAdicCompleteIdeal + 1)
    have hP : 1 ≤ Real.log Θ * ((isAdicCompleteIdeal + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hl hc1
    calc Θ = 1 * Θ := by ring
      _ ≤ (Real.log Θ * ((isAdicCompleteIdeal + 1 : ℕ) : ℝ)) * Θ := mul_le_mul_of_nonneg_right hP hFrameIdentity_4.le
      _ = Real.log Θ * (((isAdicCompleteIdeal + 1 : ℕ) : ℝ) * Θ) := by ring
  have hLogBound_45 : (N₁ : ℝ) ≤ sc.τ / sc.T * q' := by
    have hMulBound_29 : 0 ≤ sc.τ / sc.T := div_nonneg sc.valuePos_2.le hT0Impl.le
    calc (N₁ : ℝ) = sc.τ / sc.T * (N₁ * (sc.T / sc.τ)) := by field_simp
      _ ≤ sc.τ / sc.T * (N₁ * Θ ^ (((isAdicCompleteIdeal + 1 : ℕ) : ℝ) * Θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLe_103.trans (hExpEqBy_75.trans hExpEqBy_95)) (by positivity)) hMulBound_29
      _ ≤ sc.τ / sc.T * q' := mul_le_mul_of_nonneg_left hRpowLeRpowOfExponentLe_7 hMulBound_29
  have hPowEqBy_466 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * N₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0Impl]
    linarith
  have qExpansionInProof_2 : ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z := by
    rw [NNReal.coe_natCast]
    have h1Impl : ((5 * r - k : ℕ) : ℝ) ≤ 5 * r := by
      have : (5 * r - k : ℕ) ≤ 5 * r := Nat.sub_le _ _
      exact_mod_cast this
    have hPowEqPowLePowRight_79 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    linarith
  have hUnivEqLeTrans : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    have hPowEqPowLePowRight_79 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
    linarith
  refine ⟨q', N₁, hRpowLeRpowOfExponentLe_8, iN, famZMod_6 m k J q' ϖ R, FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (IsWeightedHomogeneousSingleCondition_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl),
    sc.τ / sc.T, Θ ^ (-((A + 1 : ℕ) : ℝ)), 20 * ResidueFamilyEstimates.oneInProof sc 6, 10 * ResidueFamilyEstimates.oneInProof sc 5, Z, ?_⟩
  have hPowEqAdd_5 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := hPowEqPowLePowRight_56 (10000 + 20 * ce) (hle _ hAddIdentity_453)
  refine ⟨hZBound_4, hZT, logInProof_151.trans (hPowEqLeTrans.trans hPowEqLeTrans_7), hPowEqAdd_5, div_pos sc.valuePos_2 hT0Impl, div_le_self sc.valuePos_2.le coefficientNormInProof,
    hPowEqBy_466, hGLeLamIdentity.trans hLogEqBy_127, hLogBound_45, hLogIdentity_15.trans hLogEqBy_127, qExpansionInProof_2, hUnivEqLeTrans, hLe, ?_, ?_, ?_, hMonoIdentity_66, ?_, ?_, ?_⟩
  · exact ho
  · exact FamilyOperations.rationalPoint toSInProof (pow_le_pow_right₀ hG1Impl (by norm_num)) (pow_le_pow_right₀ hG1Impl (by norm_num)) le_rfl
  · exact FamilyOperations.rationalPoint hLogFamIdentity.2 (pow_le_pow_right₀ hG1Impl (by norm_num)) (pow_le_pow_right₀ hG1Impl (by norm_num)) hOLePow
  · exact monoInProof_27 hLogFamIdentity.1 (by linarith)
  · linarith
  · linarith

end ArtinLSeries.FullImpl.SysMeasurableSumTheory
