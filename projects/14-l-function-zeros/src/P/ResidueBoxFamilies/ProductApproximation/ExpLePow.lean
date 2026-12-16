module

public import P.ResidueBoxFamilies.ProductApproximation.ZilberPinkHeightsEqToL
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixFam
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixCard3
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixE
public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix
public import P.ResidueBoxFamilies.ProductApproximation.CardCardPosIff
public import P.ResidueBoxFamilies.ProductApproximation.OneLeLog
public import P.ResidueBoxFamilies.ProductApproximation.PowLeSubmodule
public import P.ResidueBoxFamilies.ProductApproximation.MaxLePow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

set_option maxHeartbeats 800000 in
theorem expLePow_22 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ β logBound_706 : ℝ, 0 < β → 0 < logBound_706 →
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
    ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ} {eq eq₁ : ℕ} {E D R o ν U δ δ₁ aInProof_5 : ℝ},
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card (SubringOrderExponentTestData Φ β r)) → PowBoundAddBoundLamSqLeData h η β r k₀ →
    (artinLSeriesCutOutInWeight β r : ℝ) ≤ carrierInProof_13 → 1 / β ≤ carrierInProof_13 → Real.exp (-(k₀ * η)) ≤ carrierInProof_13 →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) finiteIndexInProof_18 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    ∀ ζ : ∀ α : Φ × Fin (r + 1), NeZeroFamZModCellData w sc (2 ^ eq) ((finiteIndexInProof_18 α).of_applyInProof h η), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
    CondSuccCondition s.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (aInProof_5 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
    sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 → 0 ≤ R → R ≤ Θ →
    0 ≤ o → o ≤ sc.T ^ (-(13 / 20 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ carrierInProof_13 →
    0 ≤ δ → δ ≤ 1 / 100 → 0 ≤ δ₁ → δ₁ ≤ 1 / 100 → 0 ≤ aInProof_5 → aInProof_5 ≤ 1 →
    0 ≤ E → E ≤ (sc.n : ℝ) ^ 3 → 0 ≤ D → D ≤ h * Θ →
    D ≤ h * (∑ α, MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      logBound_706 * h * Fintype.card (Φ × Fin (r + 1)) * (E + sc.n ^ 2) →
    0 ≤ ν → ν ≤ Real.sqrt (logBound_706 * r * Fintype.card (Φ × Fin (r + 1))) →
    eq₁ ≤ eq → (eq : ℝ) - eq₁ ≤ logBound_706 * sc.n →
    3 * sc.n * Real.log sc.Y + (logBound_706 + 20) * sc.n + 4 * artinLSeriesCutOutInWeight β r ≤ eq * Real.log 2 →
    (aInProof_5 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Nonempty (mvPolynomialInProof_2 w sc h η (fun p : SubringOrderExponentTestData Φ β r × Fin ⌈Θ ^ 450⌉₊ => matrixInProof_167 (β := β) h η p.1)
      (fun _ => 2 ^ (eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n))
      (h * (∑ p : SubringOrderExponentTestData Φ β r × Fin ⌈Θ ^ 450⌉₊, MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η)) *
          ((eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n : ℕ) * Real.log 2) +
        C * h * Fintype.card (SubringOrderExponentTestData Φ β r × Fin ⌈Θ ^ 450⌉₊) * (E + sc.n ^ 2))
      (Θ ^ 2100) (Θ ^ 300 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (Real.sqrt (C * sc.n * (δ + δ₁ + Real.sqrt η)))) := by
  obtain ⟨hScIdentity_24, hEInProof_20, C₁, hC₁, hCutEqMin⟩ := expLeLog_2 hH
  obtain ⟨hPowBound_159, hHsplit_6, hsplit⟩ := existsMatrixFam hH
  obtain ⟨hArtinLSeriesLog, hHdrop_4, C₃, hValuePos_31, hdrop⟩ := existsMatrixCard_3 hH
  obtain ⟨hSide_5, hSqrt_40, C₄, -, hend⟩ := existsMatrixE hH
  obtain ⟨hPowBoundMatrix, hSqrt_44, hsup⟩ := mLeLog_2 hH
  refine ⟨hScIdentity_24 + hPowBound_159 + hArtinLSeriesLog + hSide_5 + hPowBoundMatrix, hEInProof_20 + hHsplit_6 + hHdrop_4 + hSqrt_40 + hSqrt_44, fun ce hce β logBound_706 hβ hValuePos_48 => ?_⟩
  obtain ⟨c₁, hCutEqMin⟩ := hCutEqMin ce (by omega)
  obtain ⟨c₂, hsplit⟩ := hsplit ce (by omega)
  obtain ⟨c₃, hdrop⟩ := hdrop ce (by omega)
  obtain ⟨c₄, hend⟩ := hend ce (by omega)
  obtain ⟨diagonalInProof_6, hsup⟩ := hsup ce (by omega)
  have hA : 0 ≤ 60 / β + 1 := by positivity
  have hAddNonneg_6 : 0 ≤ (6 * (60 / β + 1) + 11 + 2 * logBound_706) + C₁ * ((60 / β + 1) + 2) * (logBound_706 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) := by
    have : 0 ≤ C₁ * ((60 / β + 1) + 2) * (logBound_706 + 1) := by
      have : (0 : ℝ) ≤ C₁ := by linarith
      positivity
    have : 0 ≤ C₃ * (1 + (C₁ + 2)) := by nlinarith
    linarith
  refine ⟨((6 * (60 / β + 1) + 11 + 2 * logBound_706) + C₁ * ((60 / β + 1) + 2) * (logBound_706 + 1) + 2 +
      C₃ * (1 + (C₁ + 2))) + 600, c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + diagonalInProof_6 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊,
    by linarith, ?_⟩
  intro B x carrierInProof_13 Θ w sc h η r Φ _ _ _ finiteIndexInProof_18 k₀ eq eq₁ E D R o ν U δ δ₁ aInProof_5 hx hS hN hLeTransIdentity_8 hNeZeroIffExists_11 hX s ζ hζ valuationAlgebraMap_5 extInProof hU2Impl
    hR0Impl hRBound_2 hONonneg_2 ho hrn heInProof hValueNonneg hδ hValueNonneg_65 hδ₁ hε0 hSubMemPow hE0 hE hD0 hDLeMul_2 hD realInProof_32 hν hEqBound_3 hdiff hlo isNilpotentInProof_21
  set c := c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + diagonalInProof_6 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊ with hCEqAdd
  set IsDomainHenselianLocalRingCondition := (6 * (60 / β + 1) + 11 + 2 * logBound_706) + C₁ * ((60 / β + 1) + 2) * (logBound_706 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) with extInProof_5
  set N := ⌈Θ ^ 450⌉₊ with hXIdentity_2
  set θ := (cexpInProof_2 β r).toNNReal with eNNRealOfReal_14
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hS.hLe_14
  have hValueNonneg_21 : 0 < η := hS.hValuePos_2
  have hOneBound_22 : η ≤ 1 / 10000 := hS.step.arithmeticPos
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hn0Impl : (0 : ℝ) ≤ sc.n := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hSqrt_22 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have ha0 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hL0Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hh1Impl : 1 ≤ h := (one_le_pow₀ coefficientNormInProof).trans hS.isDedekindDomainNeIsIntegral.hPowLeH
  have listHeightLog : 0 ≤ h := by linarith
  have shortInProof_3 : 0 ≤ logBound_706 * sc.n := mul_nonneg hValuePos_48.le hn0Impl
  have hLogIdentity_280 : 1 ≤ Real.log (h * sc.T) := RpowNegOneLeLogIffExpLeTheory.powLeLog_4 hh1Impl hT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hcnImpl : (c : ℝ) ≤ sc.n := by
    calc (c : ℝ) = c * 1 := (mul_one _).symm
      _ ≤ c * Real.log (h * sc.T) := mul_le_mul_of_nonneg_left hLogIdentity_280 hc0
      _ ≤ sc.n := hS.hLogBound_8
  have hc2Impl : (2000000 : ℝ) ≤ c := by exact_mod_cast (show 2000000 ≤ c by omega)
  have hRpowNatCast_2 : C₁ ≤ sc.n :=
    ((Nat.le_ceil C₁).trans (by exact_mod_cast (show ⌈C₁⌉₊ ≤ c by omega))).trans hcnImpl
  have hSqrt_15 : C₃ ≤ sc.n :=
    ((Nat.le_ceil C₃).trans (by exact_mod_cast (show ⌈C₃⌉₊ ≤ c by omega))).trans hcnImpl
  have hcTImpl : Θ ^ c ≤ sc.T := hS.step.pow_le
  have hPowEqLeTrans_24 : Θ ^ 9 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    RpowNegRpowPosOfPosTheory.powBoundInProof_378 hOneStrictBound_2 hcTImpl (by norm_num) (by push_cast; linarith)
  have hPowIdentity_636 : Θ ^ 460 ≤ sc.T ^ (1 / 2000 : ℝ) :=
    RpowNegRpowPosOfPosTheory.powBoundInProof_378 hOneStrictBound_2 hcTImpl (by norm_num) (by push_cast; linarith)
  have hPowIdentity_941 : Θ ^ 228 ≤ sc.T ^ (3 / 20 : ℝ) :=
    RpowNegRpowPosOfPosTheory.powBoundInProof_378 hOneStrictBound_2 hcTImpl (by norm_num) (by push_cast; linarith)
  obtain ⟨hNBound_5, hSqrtEqPowLePowRight⟩ := RpowNegRpowPosOfPosTheory.oneLeLog_7 (Θ := Θ) (by linarith)
  have hpowImpl : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => pow_le_pow_right₀ hOneStrictBound_2 hab
  have hTBound_3 : 2 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hFrameIdentity_4
  have ht0Impl : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hCardEqStep : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ Θ := hS.step.names
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNpos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hSqrtEqMulNonneg := Real.sqrt_nonneg η
  obtain ⟨hsq, hSqNonnegIdentity_2⟩ := RpowNegOneLeLogIffExpLeTheory.sqrtBound_23 hValueNonneg_21 hOneBound_22
  have hAddStrictBound_2 : 0 ≤ δ + Real.sqrt η := by linarith
  have hSqrtIdentity_23 : 0 ≤ 8 * δ₁ + Real.sqrt η := by linarith
  have hCardIdentity_85 : 0 ≤ 2 * (δ + Real.sqrt η) + η := by linarith
  have hSqrtIdentity_29 : 0 ≤ 2 * (8 * δ₁ + Real.sqrt η) + η := by linarith
  have hInvPosIdentity : 0 ≤ (sc.T)⁻¹ := inv_nonneg.mpr hT0Impl.le
  have hb0Impl : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hIdealEqHa : 0 ≤ sc.T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have intermediateFieldSubmatrix : MetricSpaceCountablePolynomialDep ce c₁ hEInProof_20 B x carrierInProof_13 Θ sc h η (Fintype.card (SubringOrderExponentTestData Φ β r)) :=
    MetricSpaceCountablePolynomialDep.mono hx (by omega) (by omega) le_rfl hS
  have hCardIdentity_133 : MetricSpaceCountablePolynomialDep ce diagonalInProof_6 hSqrt_44 B x carrierInProof_13 Θ sc h η (Fintype.card (SubringOrderExponentTestData Φ β r)) :=
    MetricSpaceCountablePolynomialDep.mono hx (by omega) (by omega) le_rfl hS
  have hCardEqBy_165 : ((2 * Fintype.card (SubringOrderExponentTestData Φ β r) : ℕ) : ℝ) ≤ Θ ^ 6 := by
    push_cast; linarith [hpowImpl 2 6 (by norm_num)]
  have hCardEqBy_169 : ((2 * Fintype.card (SubringOrderExponentTestData Φ β r) : ℕ) : ℝ) ≤ Θ ^ 18 := by
    push_cast; linarith [hpowImpl 2 18 (by norm_num)]
  have hWDvdN : ((Fintype.card (SubringOrderExponentTestData Φ β r × Fin N) : ℕ) : ℝ) ≤ Θ ^ 700 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * N ≤ Θ * Θ ^ 451 := mul_le_mul hCardEqStep hNBound_5 inlInr hFrameIdentity_4
      _ = Θ ^ 452 := by ring
      _ ≤ Θ ^ 700 := hpowImpl _ _ (by norm_num)
  have hCardIdentity_100 : MetricSpaceCountablePolynomialDep ce c₂ hHsplit_6 B x carrierInProof_13 (Θ ^ 6) sc h η (2 * Fintype.card (SubringOrderExponentTestData Φ β r)) :=
    MetricSpaceCountablePolynomialDep.pow hx (by norm_num) hCardEqBy_165 (MetricSpaceCountablePolynomialDep.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have hCardIdentity_116 : MetricSpaceCountablePolynomialDep ce c₃ hHdrop_4 B x carrierInProof_13 (Θ ^ 18) sc h η (2 * Fintype.card (SubringOrderExponentTestData Φ β r)) :=
    MetricSpaceCountablePolynomialDep.pow hx (by norm_num) hCardEqBy_169 (MetricSpaceCountablePolynomialDep.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have hCardIdentity_157 : MetricSpaceCountablePolynomialDep ce c₄ hSqrt_40 B x carrierInProof_13 (Θ ^ 700) sc h η (Fintype.card (SubringOrderExponentTestData Φ β r × Fin N)) :=
    MetricSpaceCountablePolynomialDep.pow hx (by norm_num) hWDvdN (MetricSpaceCountablePolynomialDep.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  obtain ⟨hSubmoduleBound_4, hLogIdentity_95, hPowLeQ_3, hUbImpl, weierstrassPInProof_15, hSubmodulePolynomial, hUt⟩ := RpowNegOneLeLogIffExpLeTheory.mulLeAdd_22 hΘ hPowEqLeTrans_24 extInProof hU2Impl
  obtain ⟨-, hsupp⟩ := hsup (w := w) (m := r) hx hCardIdentity_133 hN.hValueNonpos hX hrn hUt
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.hValueNonpos
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨this, hValueNonneg_21.le⟩))
  have hLogEqLogNonneg_17 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have hLogEqBy_88 : (sc.n : ℝ) ≤ 3 * sc.n * Real.log sc.Y := by
    have : (0 : ℝ) ≤ r * Real.log (8 * Real.exp (-(k₀ * η))) := mul_nonneg hr0 hLogEqLogNonneg_17
    linarith
  have hSqrt_11 : (eq₁ : ℝ) ≤ eq := by exact_mod_cast hEqBound_3
  have heqL : (eq : ℝ) * Real.log 2 ≤ eq := mul_le_of_le_one_right (Nat.cast_nonneg _) hL1Impl
  have hPowNePowNeZero_2 : 20 * (sc.n : ℝ) ≤ carrierInProof_13 := by linarith
  have hMulIdentity_275 : 20 * (sc.n : ℝ) ≤ eq := by linarith
  have hMulIdentity_342 : logBound_706 * sc.n ≤ carrierInProof_13 := by linarith
  have hnatImpl : 4 * artinLSeriesCutOutInWeight β r + 20 * sc.n ≤ eq₁ := by
    have : ((4 * artinLSeriesCutOutInWeight β r + 20 * sc.n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have hMulIdentity_441 : ((eq₁ - 3 * artinLSeriesCutOutInWeight β r - 8 * sc.n : ℕ) : ℝ) = eq₁ - 3 * artinLSeriesCutOutInWeight β r - 8 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * artinLSeriesCutOutInWeight β r - 8 * sc.n + 3 * artinLSeriesCutOutInWeight β r + 8 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have hMulIdentity_321 : ((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ) = eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n + 3 * artinLSeriesCutOutInWeight β r + 2 * sc.n = eq by omega)
    push_cast at this; linarith
  have hMulIdentity_432 : ((eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n : ℕ) : ℝ) = eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n + 3 * artinLSeriesCutOutInWeight β r + 9 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have hLogEqBy_219 : 3 * sc.n * Real.log sc.Y ≤ ((eq₁ - 3 * artinLSeriesCutOutInWeight β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := by
    rw [hMulIdentity_441]; exact RpowNegOneLeLogIffExpLeTheory.castDiv hL0Impl hL1Impl shortInProof_3 hn0Impl ha0 hdiff hlo
  have hLogBound_96 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * artinLSeriesCutOutInWeight β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := hsupp.trans hLogEqBy_219
  have hmono : ∀ a b : ℕ, a ≤ b → (a : ℝ) * Real.log 2 ≤ b * Real.log 2 := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hL0Impl.le
  have hLogBound_111 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * artinLSeriesCutOutInWeight β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 := hLogBound_96.trans (hmono _ _ (by omega))
  have hLogIdentity_331 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * artinLSeriesCutOutInWeight β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    hLogEqBy_219.trans (hmono _ _ (by omega))
  have hLogIdentity_233 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    hLogIdentity_331.trans (hmono _ _ (by omega))
  have hLogEqHmono : ((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ carrierInProof_13 := (hmono _ _ (by omega)).trans heInProof
  have hLogEqHmono_2 : ((eq - 3 * artinLSeriesCutOutInWeight β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ carrierInProof_13 := (hmono _ _ (by omega)).trans heInProof
  have hValueNonneg_48 : C₁ * aInProof_5 ≤ 1 / 400 := RpowNegOneLeLogIffExpLeTheory.mulBoundInProof_212 hε0 hSqrtEqMulNonneg hn1 hMulIdentity_275 hRpowNatCast_2 isNilpotentInProof_21
  have hSqrtEqSqrtNonneg_3 : 0 ≤ C₁ * aInProof_5 + Real.sqrt η := add_nonneg (mul_nonneg (by linarith) hε0) hSqrtEqMulNonneg
  have hε₁ : C₁ * aInProof_5 + Real.sqrt η ≤ 1 := by linarith
  have hSqrtIdentity_30 : 0 ≤ C₁ * aInProof_5 + Real.sqrt η + η := by linarith
  have hε₂ : C₁ * aInProof_5 + Real.sqrt η + η ≤ 1 / 2 := by linarith
  have hδ₂ : 2 * (δ + Real.sqrt η) + η ≤ 1 := by linarith
  have hSqrtIdentity_24 : 2 * (8 * δ₁ + Real.sqrt η) + η ≤ 1 := by linarith
  have ho' : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  obtain ⟨ho₁, ho₂, hWInProof_7, hSupportEqBy_7⟩ := RpowNegOneLeLogIffExpLeTheory.powBoundInProof_647 hΘ coefficientNormInProof hPowIdentity_941 hONonneg_2 ho (Real.sqrt_nonneg _) hSqrtEqPowLePowRight
  obtain ⟨hPowEqBy_288, hValueEqZero_16, hΛ, he₀⟩ := RpowNegOneLeLogIffExpLeTheory.existsMatrixDiagonal hΘ coefficientNormInProof hPowIdentity_636 inlInr hNBound_5 (Real.sqrt_nonneg _) hSqrtEqPowLePowRight
  have hCardEqBy_56 : ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * (logBound_706 * r) := by
    have h0 : 0 ≤ logBound_706 * r * Fintype.card (Φ × Fin (r + 1)) :=
      mul_nonneg (mul_nonneg hValuePos_48.le hr0) (Nat.cast_nonneg _)
    have := pow_le_pow_left₀ realInProof_32 hν 2
    rw [Real.sq_sqrt h0] at this
    linarith
  have hLe_102 : logBound_706 * r ≤ Θ := by
    have := mul_le_mul_of_nonneg_left hSqrt_22 hValuePos_48.le
    linarith
  obtain ⟨u, hunImpl⟩ := hCutEqMin (e' := eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n) (e₂ := eq₁ - 3 * artinLSeriesCutOutInWeight β r - 4 * sc.n) (matrixE := logBound_706 * r)
    hx intermediateFieldSubmatrix hN hLeTransIdentity_8 hNeZeroIffExists_11 hX s hSubmoduleBound_4 hLogIdentity_95 hR0Impl hRBound_2 hD0 hDLeMul_2 hONonneg_2 ho' hrn heInProof hValueNonneg (by linarith) hValueNonneg_65 (by linarith) realInProof_32
    hCardEqBy_56 hLe_102 (by omega) (by omega) (by omega) hLogBound_111
  have hJImpl := hunImpl hLogIdentity_233 ζ hζ aInProof_5 hε0 hSubMemPow valuationAlgebraMap_5
  have hIcoInclusion : FilterExpCondition.logInProof_3 η ≤ logInProof_13 η :=
    Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hValueNonneg_21.le)
  have epInProof_3 : ∀ P : MatrixInProof, P.SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) → P.SubringLamCondition r k₀ (logInProof_13 η) := fun P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, fun j k hjk =>
      ⟨le_trans hN.hValueNonpos (hP.2.2.2 j k hjk).1, lt_of_lt_of_le (hP.2.2.2 j k hjk).2 hIcoInclusion⟩⟩
  have hMatrixEqLog : ∀ x : SubringOrderExponentTestData Φ β r, (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) := logUnfoldMatrix hN (logInProof_90 hN s)
  have hMatrixIdentity_143 : ∀ x : SubringOrderExponentTestData Φ β r, (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) :=
    logHPos hN
  have hForAllDataIdentity : ∀ x : SubringOrderExponentTestData Φ β r, (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).SubringLamCondition r k₀ (logInProof_13 η) := fun x => epInProof_3 _ (hMatrixEqLog x)
  have hMatrixIdentity_142 : ∀ x : SubringOrderExponentTestData Φ β r, (matrixInProof_145 (Φ := Φ) (β := β) (r := r) h η k₀ x).SubringLamCondition r k₀ (logInProof_13 η) := fun x =>
    ArtinLSeries.CutOutInWeightImpl.logInProof_68 hN x.1.2 (Nat.lt_succ_iff.mp x.2.isLt)
  have hMatrixIdentity_229 : ∀ x : SubringOrderExponentTestData Φ β r, (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x).SubringLamCondition r k₀ (logInProof_13 η) := fun x =>
    ArtinLSeries.CutOutInWeightImpl.PermCondition.ltSuccIffIsLt hN.h_pos hN.hValuePos_2 hN.hValuePos hN.hLe_12 hN.hOneLeR hN.hValueNonpos x
  have hValuePos_26 : 0 ≤ cexpInProof_2 β r := by linarith [(cexpBound hN).1]
  have hArgIdentity_2 : (θ : ℝ) = cexpInProof_2 β r := by rw [eNNRealOfReal_14]; exact Real.coe_toNNReal _ hValuePos_26
  have hByIdentity_123 : (sc.T)⁻¹ ≤ (θ : ℝ) := by
    rw [hArgIdentity_2]
    have : (sc.T)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [(cexpBound hN).1]
  have hOneLeExp : (θ : ℝ) ≤ 1 := by rw [hArgIdentity_2]; exact (cexpBound hN).2
  have hS0 : 0 ≤ ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hPowEqBy_190 : ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ artinLSeriesCutOutInWeight β r + 1 := sumLeAdd hN
  have hSqrt_32 : C₁ ≤ Θ := by linarith
  have hUnfoldIdentity_10 : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  obtain ⟨hLeTransIdentity_24, hRankBoundCard⟩ := RpowNegOneLeLogIffExpLeTheory.rankBound (S := ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) (W := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ))
    (ρ := (artinLSeriesCutOutInWeight_2 β r : ℝ)) (X := logBound_706 * r + 1) hΘ hS0 (by linarith) hD0 hDLeMul_2 (by linarith) hSqrt_32 listHeightLog
    (Nat.cast_nonneg _) hCardEqStep (Nat.cast_nonneg _) (by linarith)
    (add_nonneg (mul_nonneg hValuePos_48.le hr0) zero_le_one) (by linarith)
  have hPowBound_73 : (∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D + C₁ * h * Fintype.card (SubringOrderExponentTestData Φ β r) * artinLSeriesCutOutInWeight_2 β r * (logBound_706 * r + 1) ≤
      h * Θ ^ 6 := by linarith
  obtain ⟨topIdentity_2⟩ := hsplit (K := matrixInProof_144 (β := β) h η finiteIndexInProof_18) (P' := matrixInProof_145 (Φ := Φ) (β := β) (r := r) h η k₀)
    (P := matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η) (m := r) (e := eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n)
    (ex := eq - 3 * artinLSeriesCutOutInWeight β r - 4 * sc.n) (e₂ := eq₁ - 3 * artinLSeriesCutOutInWeight β r - 4 * sc.n) (e₃ := eq₁ - 3 * artinLSeriesCutOutInWeight β r - 8 * sc.n)
    (ε := C₁ * aInProof_5 + Real.sqrt η) (U := U - 3 * Θ) (R := Θ ^ 6) θ u.u hx hCardIdentity_100 hN.hValueNonpos hX hrn hForAllDataIdentity hMatrixIdentity_142 hMatrixIdentity_229 hByIdentity_123
    hOneLeExp (cexpToNNReal_2 hN s) (cexpToNNReal hN) hPowLeQ_3 hUbImpl (by positivity) le_rfl hLeTransIdentity_24 hPowBound_73
    (add_nonneg (mul_nonneg hFrameIdentity_4 hONonneg_2) hb0Impl) ho₁ hLogEqHmono hAddStrictBound_2 (by linarith) hSqrtIdentity_23 (by linarith) hSqrtEqSqrtNonneg_3 hε₁ hLogIdentity_233
    (by omega) (by omega) (by omega) (by omega) hLogBound_96 hJImpl u.rat u.abv u.upper u.mod
  have hPowEqPowMul_19 : (Θ ^ 6) ^ 3 ≤ Θ ^ 18 := by rw [← pow_mul]
  have hPowBound_75 : (∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D + C₁ * h * Fintype.card (SubringOrderExponentTestData Φ β r) * artinLSeriesCutOutInWeight_2 β r * (logBound_706 * r + 1) + h ≤
      h * Θ ^ 18 := hRankBoundCard.trans (mul_le_mul_of_nonneg_left (hpowImpl 6 18 (by norm_num)) listHeightLog)
  have hPowEqPowMul_12 : (Θ ^ 18) ^ 25 ≤ (N : ℝ) := by rw [← pow_mul]; exact Nat.le_ceil _
  have memComplSingletonIff_2 : (22 : ℝ) ≤ Θ ^ 18 := by linarith [le_self_pow₀ hOneStrictBound_2 (show 18 ≠ 0 by norm_num)]
  have powLePowIffRightOfLtOne : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  obtain ⟨v, hHdrop_3, hHdrop_5, hHdrop, hHdrop_2⟩ := hdrop N hx hCardIdentity_116 weierstrassPInProof_15 hSubmodulePolynomial (by positivity) hPowEqPowMul_19 (by linarith) hPowBound_75
    (add_nonneg (add_nonneg (mul_nonneg hFrameIdentity_4 hONonneg_2) hb0Impl) hb0Impl) ho₂ hrn hLogEqHmono hCardIdentity_85 hδ₂ hSqrtIdentity_29 hSqrtIdentity_24 hSqrtIdentity_30 hε₂ hMatrixEqLog hMatrixIdentity_143 (by norm_num) memComplSingletonIff_2 hInvPosIdentity powLePowIffRightOfLtOne
    (by omega) hLogIdentity_331 hPowEqPowMul_12 hPowEqBy_288 topIdentity_2
  set D₃ : ℝ := (N : ℝ) * ((∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D + C₁ * h * Fintype.card (SubringOrderExponentTestData Φ β r) * artinLSeriesCutOutInWeight_2 β r *
      (logBound_706 * r + 1) + h - h * (∑ α, MatrixInProof.wt (matrixInProof_131 θ (matrixInProof_144 (β := β) h η finiteIndexInProof_18) α) η r 0 (FilterExpCondition.logInProof_3 η)) *
      ((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) +
      C₃ * h * Fintype.card (SubringOrderExponentTestData Φ β r) * N * ((sc.n : ℝ) ^ 2 + (C₁ * aInProof_5 + Real.sqrt η + η) * sc.n *
        (((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2) with logInProof_200
  have hv' : RationalPointInProof v ((Θ ^ 18) ^ 13 * Real.sqrt N) (max D₃ 0)
      (Real.sqrt N * (Θ * o + sc.T ^ (-(9 / 10 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ))) :=
    rationalPoint hHdrop_3 le_rfl (le_max_left _ _) le_rfl
  have hLeTransIdentity_95 : η ≤ 1 / 10 ^ 4 := le_of_le_of_eq hOneBound_22 (by norm_num)
  have hValueNonneg_137 : 0 ≤ ∑ x, MatrixInProof.wt (matrixInProof_131 θ (matrixInProof_144 (β := β) h η finiteIndexInProof_18) x) η r 0 (FilterExpCondition.logInProof_3 η) :=
    Finset.sum_nonneg fun x _ => (logLeM hValueNonneg_21 hLeTransIdentity_95 ((minLeMinRightMinLeLeft θ hMatrixEqLog x).2.1)).1
  have hSubmoduleNonneg : 0 ≤ ∑ x, MatrixInProof.wt (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (FilterExpCondition.logInProof_3 η) :=
    Finset.sum_nonneg fun x _ => (logLeM hValueNonneg_21 hLeTransIdentity_95 ((hMatrixIdentity_143 x).2.1)).1
  have hLogIdentity_383 : 0 ≤ ((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) hL0Impl.le
  have hMaxEqBy_36 : max D₃ 0 ≤ h * Θ ^ 700 := by
    refine max_le ?_ (mul_nonneg listHeightLog (by positivity))
    exact RpowNegOneLeLogIffExpLeTheory.powBoundInProof_725 hΘ inlInr hNBound_5 hRankBoundCard
      (mul_nonneg (mul_nonneg (mul_nonneg listHeightLog hValueNonneg_137) (Nat.cast_nonneg _)) hL0Impl.le) (by linarith) (by linarith) listHeightLog
      (Nat.cast_nonneg _) hCardEqStep hn0Impl (by linarith) hSqrtIdentity_30 (by linarith) hLogIdentity_383 (by linarith)
  have hMatrixIdentity_213 : ∀ p : SubringOrderExponentTestData Φ β r × Fin N, (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η p.1).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) :=
    fun p => logHPos hN p.1
  haveI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  obtain ⟨st⟩ := hend (P := fun p : SubringOrderExponentTestData Φ β r × Fin N => matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η p.1) (m := r)
    (e₃ := eq₁ - 3 * artinLSeriesCutOutInWeight β r - 8 * sc.n) (e'' := eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n) v hx hCardIdentity_157 weierstrassPInProof_15 hSubmodulePolynomial (by positivity) hValueEqZero_16
    (le_max_right _ _) hMaxEqBy_36 (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (add_nonneg (mul_nonneg hFrameIdentity_4 hONonneg_2) hb0Impl) hb0Impl)) hb0Impl) hWInProof_7 hrn hLogEqHmono_2 hCardIdentity_85 hδ₂ hSqrtIdentity_29 hSqrtIdentity_24 hMatrixIdentity_213
    hv' hHdrop hHdrop_2 (by positivity) hΛ (mul_nonneg (by positivity) hInvPosIdentity) he₀ hHdrop_5 (by omega) (by omega) (by omega)
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have hMultisetEqNatDegree : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) = Fintype.card (Φ × Fin (r + 1)) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)), Fintype.card_fin]; push_cast; ring
  have hMatrixBound_19 : ∑ x, MatrixInProof.wt (matrixInProof_131 θ (matrixInProof_144 (β := β) h η finiteIndexInProof_18) x) η r 0 (FilterExpCondition.logInProof_3 η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * r := by
    rw [← hMultisetEqNatDegree]
    calc _ ≤ ∑ _x : SubringOrderExponentTestData Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (logLeM hValueNonneg_21 hLeTransIdentity_95 ((minLeMinRightMinLeLeft θ hMatrixEqLog x).2.1)).2
      _ = _ := by simp
  have hMatrixBound_22 : ∑ x, MatrixInProof.wt (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (FilterExpCondition.logInProof_3 η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * r := by
    rw [← hMultisetEqNatDegree]
    calc _ ≤ ∑ _x : SubringOrderExponentTestData Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (logLeM hValueNonneg_21 hLeTransIdentity_95 ((hMatrixIdentity_143 x).2.1)).2
      _ = _ := by simp
  have hSW : (∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * (∑ α, MatrixInProof.wt (finiteIndexInProof_18 α) η r 0 ⌈Real.log 1.9 / η⌉) =
      ∑ x : SubringOrderExponentTestData Φ β r, MatrixInProof.wt (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x) η r 0 (FilterExpCondition.logInProof_3 η) := by
    rw [matrixInProof_518 hN finiteIndexInProof_18]
    congr 1
    exact Finset.sum_congr rfl fun α _ => (matrixIdentity_637 hN s α).symm
  have hMulBound_59 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ (60 / β + 1) * sc.n := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 * (r : ℝ) / β from div_nonneg (by positivity) hβ.le)
    have h2 : 60 * (r : ℝ) / β ≤ 60 / β * sc.n := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have h3 : (artinLSeriesCutOutInWeight β r : ℝ) = (⌈60 * (r : ℝ) / β⌉₊ : ℝ) := rfl
    rw [h3]; linarith
  have hSqrtBound_10 : (C₁ * aInProof_5 + Real.sqrt η + η) * sc.n * (((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (C₁ + 2) * (sc.n : ℝ) ^ 2 := by
    have y0Impl : 1 * Real.sqrt η ≤ (C₁ + 1) * Real.sqrt η := mul_le_mul_of_nonneg_right (by linarith) hSqrtEqMulNonneg
    have y1Impl : C₁ * aInProof_5 + Real.sqrt η + η ≤ (C₁ + 2) * (aInProof_5 + Real.sqrt η) := by linarith
    have y2 : (((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (eq : ℝ) ^ 2 :=
      pow_le_pow_left₀ hLogIdentity_383 ((hmono _ _ (by omega)).trans heqL) 2
    calc _ ≤ (C₁ + 2) * (aInProof_5 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right y1Impl hn0Impl) y2 (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hn0Impl)
      _ = (C₁ + 2) * ((aInProof_5 + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2) := by ring
      _ ≤ (C₁ + 2) * (sc.n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left isNilpotentInProof_21 (by linarith)
  have hAddLePow_3 := He'0HrTheory.powLeSubmodule_6 (h := h) (N := (N : ℝ)) (M := (Fintype.card (Φ × Fin (r + 1)) : ℝ))
    (n := (sc.n : ℝ)) (r := (r : ℝ)) (r' := (artinLSeriesCutOutInWeight β r : ℝ)) (ρ := (artinLSeriesCutOutInWeight_2 β r : ℝ)) (logBound_706 := logBound_706) (C₁ := C₁) (C₃ := C₃)
    (E := E) (D := D) (ε := C₁ * aInProof_5 + Real.sqrt η + η) (L := Real.log 2) (A := 60 / β + 1) (K₁ := C₁ + 2)
    (eq := (eq : ℝ)) (eA := ((eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n : ℕ) : ℝ)) (e' := ((eq - 3 * artinLSeriesCutOutInWeight β r - 2 * sc.n : ℕ) : ℝ))
    listHeightLog (by exact_mod_cast hNpos) hM1 hn1 hr0 hSqrt_22 ha0 hA hMulBound_59 hUnfoldIdentity_10 hValuePos_48.le (by linarith) (by linarith) hE0 hL0Impl.le
    hL1Impl hD hS0 hPowEqBy_190 hSW (matrixCexp hN s) hValueNonneg_137 hMatrixBound_19 hSubmoduleNonneg hMatrixBound_22 (by rw [hMulIdentity_321]; linarith)
    (by rw [hMulIdentity_321]; linarith) (by rw [hMulIdentity_432]; linarith) (by rw [hMulIdentity_432]; linarith) (by linarith) hSqrtBound_10
  have hAddLeMatrix : D₃ + h ≤ h * ((N : ℝ) * ∑ x, MatrixInProof.wt (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (FilterExpCondition.logInProof_3 η)) *
      (((eq₁ - 3 * artinLSeriesCutOutInWeight β r - 9 * sc.n : ℕ) : ℝ) * Real.log 2) +
      IsDomainHenselianLocalRingCondition * h * (Fintype.card (Φ × Fin (r + 1)) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * N) * (E + (sc.n : ℝ) ^ 2) := by
    rw [logInProof_200, hMultisetEqNatDegree]; exact hAddLePow_3
  have hSummableNormMulPowIdentity : ∑ p : SubringOrderExponentTestData Φ β r × Fin N, MatrixInProof.wt (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η) =
      (N : ℝ) * ∑ x, MatrixInProof.wt (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (FilterExpCondition.logInProof_3 η) := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  have hCardIdentity_91 : ((Fintype.card (SubringOrderExponentTestData Φ β r × Fin N) : ℕ) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * N := by
    rw [Fintype.card_prod (SubringOrderExponentTestData Φ β r), Fintype.card_fin]; push_cast; rw [hMultisetEqNatDegree]
  refine (mvPolynomialInProof_2.mono ?_ ?_ ?_ ?_ st).elim fun s' _ => ⟨s'⟩
  · rw [hSummableNormMulPowIdentity, hCardIdentity_91]
    refine RpowNegOneLeLogIffExpLeTheory.maxLePow_11 listHeightLog ?_ ?_ hE0 hn1 hAddNonneg_6 hAddLeMatrix
    · exact mul_nonneg (mul_nonneg listHeightLog (mul_nonneg inlInr hSubmoduleNonneg)) (mul_nonneg (Nat.cast_nonneg _) hL0Impl.le)
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith))
        (by exact_mod_cast hNpos)
  · rw [← pow_mul]
  · exact hSupportEqBy_7
  · exact RpowNegOneLeLogIffExpLeTheory.filterLeDist hn0Impl hValueNonneg hValueNonneg_65 hSqrtEqMulNonneg hSqNonnegIdentity_2 (by linarith)

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
