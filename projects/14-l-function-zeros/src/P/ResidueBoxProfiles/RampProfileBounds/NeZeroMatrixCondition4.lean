module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.MatrixNeZeroCondition
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix
public import P.ResidueBoxProfiles.RampProfileBounds.ValuationSubring3
public import P.ResidueBoxProfiles.RationalPointProperty.ExistsNeZeroFam
public import P.ResidueBoxProfiles.RationalPointProperty.ExistsNeZeroLog2
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModEvalIdentity
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroLeLog
public import P.ResidueBoxProfiles.RampProfileBounds.SumEqCard
public import P.ResidueBoxProfiles.RampProfileBounds.ZModValuationSubring
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
public import P.ResidueBoxProfiles.RampProfileBounds.SumIdentity
public import P.ResidueBoxFamilies.CoefficientNets.PowBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def NeZeroMatrixCondition_3 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ} {R₀ : ℕ} {Θ envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39 → Real.log q ≤ z → 1 ≤ z →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ → artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10 →
    ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun x : SubringOrderExponentTestData Φ β r => (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η)
      (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) lo (U - C * Real.log sc.T - 2 * artinLSeriesCutOutInWeight β r)
      (δ + C * ResidueFamilyEstimates.oneInProof sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + C * realInProof_39)

theorem matrixInProof_646 : NeZeroMatrixCondition_3 := by
  obtain ⟨spanBoundSubmodule, hHrr_3, hI⟩ := maxCoefficientNorm
  obtain ⟨matrixInProof_11, hRLeG⟩ := BoxNeZeroTheory.existsNeZeroLog_8
  obtain ⟨C1, hNormEqLtOfLtOfLe, toSInProof⟩ := BoxNeZeroTheory.existsNeZeroFam
  refine ⟨spanBoundSubmodule + matrixInProof_11 + 4000, 100 + 10 * |hHrr_3| + 20 * C1, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z R₀ Θ envInProof US zc
    hN hT s hqqImpl hPowEqLeTrans_14 hCardLeR hqz hz hR₀ hMulBound_38 hS₁ hD isLtInProof_6 hU
  unfold ResidueFamilyEstimates.AlgebraMapCondition_2
  intro Q _ hQq hPosOfNeZeroIdentity J
  rcases isEmpty_or_nonempty (SubringOrderExponentTestData Φ β r) with hE | hNe
  · refine FamilyOperations.actInProof (RpowNegOneStopTheory.zMod_180 _ _) ?_
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨x₀⟩ := hNe
  have env := isLtInProof_6.env
  have h10Impl : (100 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hTBound_2 : (100 : ℝ) ≤ sc.T := h10Impl.trans hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  clear h10Impl
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hMatrixIdentity_236 : 4000 ≤ spanBoundSubmodule + matrixInProof_11 + 4000 := by omega
  have ihxInProof_3 := abs_nonneg hHrr_3
  have hLogEqBy_113 : hHrr_3 ≤ 100 + 10 * |hHrr_3| + 20 * C1 := by have := le_abs_self hHrr_3; linarith
  have hAddIdentity_344 : C1 ≤ 100 + 10 * |hHrr_3| + 20 * C1 := by linarith
  have hValueNonneg_96 : (20 : ℝ) ≤ 100 + 10 * |hHrr_3| + 20 * C1 := by linarith
  have hr1 : 1 ≤ r := hN.hOneLeR
  have hrr' : r ≤ artinLSeriesCutOutInWeight β r := by
    have hβ := hN.hValuePos
    have hβ' := hN.hLe_12
    have hle : (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]
      have h1 : (r : ℝ) * β ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (Nat.cast_nonneg r)
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have := hle.trans (Nat.le_ceil _)
    unfold artinLSeriesCutOutInWeight
    exact_mod_cast this
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by
    have : (1 : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast (hr1.trans hrr')
    exact this.trans isLtInProof_6.realInProof_8
  have hPowBound_3 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans env.hPowBound_10
  have hExpEqMinLeRight : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ 3 * Θ := by
    unfold artinLSeriesCutOutInWeight_2
    push_cast
    have h1 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ Θ := isLtInProof_6.realInProof_8
    have h2 : (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hrr'
    linarith
  have hMulEqBy_222 : 3 * Θ ≤ sc.T := by
    rcases le_or_gt Θ 3 with h3 | h3
    · linarith only [h3, hTBound_2]
    · nlinarith only [h3, hPowBound_3]
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast this
  have hAddEqBy_112 : (artinLSeriesCutOutInWeight β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have : (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r = artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
    push_cast
    linarith
  have intermediateFieldInProof_131 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans env.maxBound
  have listHeightLog : 0 < h := hN.h_pos
  have hBMembershipEqLtOfLtOfLe : 0 < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_3; positivity
  have integerInProof_19 : sc.T ^ 2 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
    unfold artinLSeriesCutOutInWeight_3
    nlinarith only [intermediateFieldInProof_131, mul_le_mul_of_nonneg_left algebraMapInProof_148 listHeightLog.le, listHeightLog]
  have hEqInProof_37 : sc.T ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by nlinarith only [integerInProof_19, coefficientNormInProof]
  have hErrBound : ∀ k, 0 ≤ ResidueFamilyEstimates.oneInProof sc k := fun k => by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hcard : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (artinLSeriesCutOutInWeight β r + 1)), Fintype.card_fin]
    push_cast
    ring
  have hCardEqCardPosIff : (1 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hCardEqCardPosIff
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) =
      Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hcWImpl : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    isLtInProof_6.card_le.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hU0Impl : 0 ≤ U := by
    have := isLtInProof_6.arithmeticAllDegreesFormLe
    have : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hUS : U ≤ US := by have := isLtInProof_6.hPowLeSide; linarith
  have hUBound_6 : envInProof ≤ lo := isLtInProof_6.hLoBound
  obtain ⟨inlInProof, -, hxm⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x₀, Finset.mem_univ _⟩ Q
  have hQdisj : ∀ x, Q x ≤ Finset.univ.sup Q := fun x => Finset.le_sup (Finset.mem_univ x)
  have hM1 : 1 ≤ Finset.univ.sup Q := (Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q x₀))).trans (hQdisj x₀)
  have hLogEqBy_33 : Real.log (Finset.univ.sup Q : ℕ) ≤ U - 20 * Real.log sc.T - 2 * artinLSeriesCutOutInWeight β r := by
    rw [hxm]
    have := (hPosOfNeZeroIdentity inlInProof).2
    linarith only [this, mul_nonneg (sub_nonneg.2 hValueNonneg_96) hLogBound_37]
  obtain ⟨Q₀, FixMemMvPolynomialSymplecticGroup, hAevalNeMapZero, hCastPosIdentity_8, hMaxEqLeTrans_6, hqInProof, hHrr_5, hHrr_4, elimInProof_181⟩ :=
    BoxNeZeroTheory.neZeroLeLog_2 hMatrixIdentity_236 hN isLtInProof_6 hqz hz hM1 hLogEqBy_33
  have : NeZero Q₀ := ⟨hAevalNeMapZero.ne'⟩
  have : NeZero FixMemMvPolynomialSymplecticGroup := ⟨hCastPosIdentity_8.ne'⟩
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hPowEqPowLePowRight_46 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hCastPosIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hPosOfNeZeroIdentity_9 : ∀ x, (0 : ℝ) < Q x := fun x => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q x))
  have hPowIdentity_481 : ∀ x, (Q x : ℝ) * sc.T ^ 4 ≤ Q₀ := fun x =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQdisj x) (by positivity)).trans hMaxEqLeTrans_6
  have realInProof_98 : ∀ x, (q' : ℝ) * sc.T ^ 4 ≤ Q x := fun x =>
    (mul_le_mul_of_nonneg_left hPowEqPowLePowRight_46 hCastPosIdentity_2.le).trans (hQq x)
  have hHcoordEachIdentity_2 : ∀ x, (Q x : ℝ) ≤ Q₀ := fun x => by nlinarith only [hPowIdentity_481 x, hPosOfNeZeroIdentity_9 x, hcoordEach_2]
  have hPowEqLeTrans_63 : (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := (realInProof_98 x₀).trans (hHcoordEachIdentity_2 x₀)
  have hfac : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 := by
    have h4 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
    have hr : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ _)]
    have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have idealInProof_67 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h4 hr
    exact one_le_mul_of_one_le_of_one_le idealInProof_67 hExpBound_10
  have hPosOfNeZeroIdentity_5 : (0 : ℝ) < Q₀ := by exact_mod_cast hAevalNeMapZero
  have hHrr_2 : (Q₀ : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by nlinarith only [hHrr_5, hfac, hPosOfNeZeroIdentity_5]
  have hLogEqBy_21 : lo ≤ Real.log Q₀ := (hPosOfNeZeroIdentity x₀).1.trans (Real.log_le_log (hPosOfNeZeroIdentity_9 x₀) (hHcoordEachIdentity_2 x₀))
  have hLogEqLogLeLog_4 : Real.log Q₀ ≤ Real.log FixMemMvPolynomialSymplecticGroup := Real.log_le_log hPosOfNeZeroIdentity_5 hHrr_2
  have hLogIdentity_145 : lo ≤ Real.log FixMemMvPolynomialSymplecticGroup := hLogEqBy_21.trans hLogEqLogLeLog_4
  have hLogEqLogNonneg_146 : 0 ≤ Real.log Q₀ := Real.log_nonneg (by exact_mod_cast hAevalNeMapZero)
  have hLogEqLogNonneg_57 : 0 ≤ Real.log FixMemMvPolynomialSymplecticGroup := hLogEqLogNonneg_146.trans hLogEqLogLeLog_4
  have hprodImpl : ∀ N : ℕ, Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (N : ℝ)) =
      Fintype.card (SubringOrderExponentTestData Φ β r) * Real.log N := by
    intro N
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hLogEqBy_91 : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [hprodImpl]
    calc (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * Real.log FixMemMvPolynomialSymplecticGroup
        ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul isLtInProof_6.card_le (elimInProof_181.trans hUT) hLogEqLogNonneg_57 (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hLogBound_90 : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (Q₀ : ℝ)) + Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [hprodImpl, hprodImpl]
    have h2 : Real.log Q₀ + Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    calc (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * Real.log Q₀ + Fintype.card (SubringOrderExponentTestData Φ β r) * Real.log FixMemMvPolynomialSymplecticGroup
        = (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * (Real.log Q₀ + Real.log FixMemMvPolynomialSymplecticGroup) := by ring
      _ ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul isLtInProof_6.card_le h2 (by linarith) (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hMulEqLinearCombination : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    refine le_trans ?_ hqqImpl
    have ltTransPolynomialIdentityLt : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r ≤ 4 ^ artinLSeriesCutOutInWeight β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by positivity
    calc (3 : ℝ) ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4
        ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ltTransPolynomialIdentityLt hr0) hCastPosIdentity_2.le) hPowEqPowLePowRight_46
            (by positivity) (by positivity)
      _ = 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * q' := by ring
  have hLogIdentity_289 : ∀ α, (finiteIndexInProof_18 α).SubringLamCondition r k₀ (logInProof_13 η) := fun α =>
    RpowNegOneStopTheory.hrAntitoneNatOfSuccLe hr1 (ToNNRealOneToNNRealLeToNNRealTheory.castPosUnfold hN _) (s.hAddBound_3 α) (s.hLe_24 α)
  let adjoinMembership_3 : ∀ α, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((finiteIndexInProof_18 α).of_applyInProof h η) := fun α =>
    Classical.choice ((isLtInProof_6.logInProof_10 (finiteIndexInProof_18 α) (hLogIdentity_289 α)).1 FixMemMvPolynomialSymplecticGroup (hUBound_6.trans hLogIdentity_145) (elimInProof_181.trans hUS))
  let J₀ : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q₀ ((matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η) := fun x =>
    Classical.choice ((isLtInProof_6.logInProof_10 _ (submoduleMatrixLog hN (hLogIdentity_289 x.1) (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₀
      (hUBound_6.trans hLogEqBy_21) ((hLogEqLogLeLog_4.trans elimInProof_181).trans hUS))
  have hValueNonneg : 0 ≤ δ := isLtInProof_6.hValueNonneg_8
  have hA := s.abv (fun _ => FixMemMvPolynomialSymplecticGroup) (fun _ => hHrr_4) (fun _ => ⟨hLogIdentity_145, elimInProof_181⟩) adjoinMembership_3
  have hW := SqrtMulBoxTheory.zModValuationSubring (β := β) (mul_nonneg hValueNonneg (Real.sqrt_nonneg _)) hA
  have hAevalIdentityIdentity_2 := FamilyOperations.actSmul hW (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)
  have hMod := BoxNeZeroTheory.valuationSubringInProof_56 (S := sc.T ^ (1 / 2 : ℝ)) hT adjoinMembership_3 hcWImpl (elimInProof_181.trans hUT)
    (by rw [← hprodImpl]; exact hLogEqBy_91)
  have hSmulIdentity_14 := FamilyOperations.smulInProof (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) hMod
  have hValueNeZero_21 : ∀ i : Fin 3, Le zMod_2
      (setoidInProof (β := β) (some (onePointZMod_3 i)) Q₀ (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (adjoinMembership_3 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) s.y))
      (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) +
        ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) +
        8 * toFunToLex (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) + ResidueFamilyEstimates.oneInProof sc 5) := by
    intro i
    have hvImpl : ∀ u : ℤ, some (onePointZMod_3 i) = some u → |u| ≤ 2 := by
      intro u hu
      rw [Option.some.injEq] at hu
      subst hu
      fin_cases i <;> simp [onePointZMod_3]
    have hE := ShiftedCoefficientFamilies.zModEvalIdentity (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (Q := fun _ => FixMemMvPolynomialSymplecticGroup)
      (q := fun _ => q) (Q' := fun _ => Q₀) (q' := fun _ => q') hT (some (onePointZMod_3 i)) hvImpl (2 * r : ℝ≥0)
      hAddEqBy_112 _ _ hAevalIdentityIdentity_2 hSmulIdentity_14 hLogEqBy_91 (fun _ => hPowEqLeTrans_63) (fun _ _ => hMulEqLinearCombination) hLogBound_90 hcWImpl
    have h2 := FamilyOperations.actSmul hE ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
    refine FamilyOperations.actInProof h2 ?_
    rw [NNReal.coe_inv]
    have hx : (0 : ℝ) < ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) : ℝ) := by push_cast; linarith
    have hx1 : (1 : ℝ) ≤ ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) : ℝ) := by push_cast; exact algebraMapInProof_148
    generalize ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) : ℝ) = X at hx hx1 ⊢
    have hXne : X ≠ 0 := hx.ne'
    rw [mul_add, mul_add, mul_add, inv_mul_cancel_left₀ hXne, inv_mul_cancel_left₀ hXne, mul_assoc X 8,
      inv_mul_cancel_left₀ hXne]
    have : X⁻¹ * ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
      calc X⁻¹ * ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 * ResidueFamilyEstimates.oneInProof sc 5 :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hx1) (hErrBound 5)
        _ = ResidueFamilyEstimates.oneInProof sc 5 := one_mul _
    linarith
  have htposImpl : 0 < Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := Real.toNNReal_pos.mpr hBMembershipEqLtOfLtOfLe
  have htrImpl : ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r :=
    Real.coe_toNNReal _ hBMembershipEqLtOfLtOfLe.le
  obtain ⟨R₀', hPowBound_89⟩ : ∃ n : ℕ, n = ⌈artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2⌉₊ + 2 := ⟨_, rfl⟩
  have hG0Impl : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
  have hPowEqBy_475 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [hPowBound_89]
    push_cast
    linarith [Nat.le_ceil (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2)]
  have hPowEqBy_781 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [hPowBound_89]
    push_cast
    have hc := Nat.ceil_lt_add_one (mul_nonneg hBMembershipEqLtOfLtOfLe.le hG0Impl)
    have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := by nlinarith only [intermediateFieldInProof_131, coefficientNormInProof]
    have hG : (h * sc.T) ^ 2 ≤ sc.G := (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)).trans env.hPowBound_5
    have hG1Impl : 1 ≤ sc.G := by nlinarith only [hG, hMulEqOneLeMulOfOneLeOfOneLe]
    have hMulEqMulNonneg_3 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r ≤ 7 / 5 * (h * sc.T) := by
      unfold artinLSeriesCutOutInWeight_3
      linarith only [mul_le_mul_of_nonneg_left (hExpEqMinLeRight.trans hMulEqBy_222) listHeightLog.le]
    have hTT : sc.T ≤ h * sc.T := by nlinarith only [intermediateFieldInProof_131, coefficientNormInProof]
    have hx : 100 ≤ h * sc.T := le_trans hTBound_2 hTT
    have hx2 : 100 * (h * sc.T) ≤ (h * sc.T) ^ 2 := by nlinarith only [hx]
    have liftInProof_38 : sc.G ≤ sc.G ^ 2 := by nlinarith only [hG1Impl]
    have h3 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r + 3 ≤ sc.G ^ 2 := by linarith only [hMulEqMulNonneg_3, hG, liftInProof_38, hx2, hx]
    have h4 := mul_le_mul_of_nonneg_right h3 hG0Impl
    have hG2Impl : 1 ≤ sc.G ^ 2 := le_trans hG1Impl liftInProof_38
    linarith only [hc, h4, hG2Impl]
  have hONonneg_2 : 0 ≤ o := isLtInProof_6.hONonneg
  have hLtOfLtOfLeIdentity_21 : 0 ≤ realInProof_39 := by
    have h1 := hCardLeR.hLe_9
    have h2 : 0 < 1 / S₁ := one_div_pos.2 (lt_of_lt_of_le (by norm_num) hCardLeR.hPowBound_6)
    linarith
  have hSqrtEqBy_40 : ResidueFamilyEstimates.oneInProof sc 6 ≤ ResidueFamilyEstimates.oneInProof sc 6 + C1 * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39) := by
    have : 0 ≤ C1 * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39) := by positivity
    linarith
  have hSqrtBound_13 : C1 * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39) ≤
      ResidueFamilyEstimates.oneInProof sc 6 + C1 * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39) := by
    linarith [hErrBound 6]
  have hHfLe : ParWidthFactorialBoundTestData matrixInProof_11 Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 :=
    ParWidthFactorialBoundTestData.mono (by omega) (RpowNegOneStopTheory.envExpBound isLtInProof_6)
  have hHrr : ParWidthFactorialBoundTestData spanBoundSubmodule Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 :=
    ParWidthFactorialBoundTestData.mono (by omega) (RpowNegOneStopTheory.envExpBound isLtInProof_6)
  have hAdjoinMembershipIdentity_6 := hRLeG hN hHfLe (elimInProof_181.trans hUS) ((hLogEqLogLeLog_4.trans elimInProof_181).trans hUS) adjoinMembership_3
  have hCoeffCondition : ∀ i : Fin 3, CoeffCondition_3
      (setoidInProof (β := β) (some (onePointZMod_3 i)) Q₀ (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (adjoinMembership_3 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      ((R₀' : ℝ) / ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ))
      (ResidueFamilyEstimates.oneInProof sc 6 + C1 * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39)) := by
    intro i
    refine RpowNegOneStopTheory.coeffCondition_16 (MeasureTheoryMonoTheory.coeffCondition_4 (hAdjoinMembershipIdentity_6 i) ?_) hSqrtEqBy_40
    rw [htrImpl, le_div_iff₀ hBMembershipEqLtOfLtOfLe]
    linarith
  have kInProof : (0 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by positivity
  have hr0 : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by positivity
  have hSqrtCard : C1 * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
      (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ := by
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hS₁ ⊢
    have hS0 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hCardLeR.hPowBound_6
    rcases le_or_gt 0 X with hX | hX
    · have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAddIdentity_344 kInProof) hX) hr0
      linarith
    · have hp : 0 ≤ C1 * artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, hS0]
  have hAevalAevalIdentity_4 := toSInProof (q' := q') s.y hN hCardLeR s.rat hqz hz hSqrtCard hD
  have hCoeffConditionEqValuationSubring : ∀ i : Fin 3, CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) s.y))
      ((R₀ : ℝ) / ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ))
      (ResidueFamilyEstimates.oneInProof sc 6 + C1 * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39)) := by
    intro i
    refine RpowNegOneStopTheory.coeffCondition_16 (MeasureTheoryMonoTheory.coeffCondition_4 (BoxShearEstimates.coeffCondition_7 (hAevalAevalIdentity_4 i)) ?_) hSqrtBound_13
    rw [htrImpl, le_div_iff₀ hBMembershipEqLtOfLtOfLe]
    have hrestImpl : 0 ≤ (100 + 10 * |hHrr_3| + 20 * C1) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + 1) := by positivity
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hR₀ ⊢
    rcases le_or_gt 0 X with hX | hX
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAddIdentity_344 hX) hr0
      have h2 := mul_le_mul_of_nonneg_left
        (show C1 * X * (artinLSeriesCutOutInWeight β r + 1) ≤ (100 + 10 * |hHrr_3| + 20 * C1) * X * (artinLSeriesCutOutInWeight β r + 1) +
          (100 + 10 * |hHrr_3| + 20 * C1) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (o + 1) by linarith) hBMembershipEqLtOfLtOfLe.le
      linarith only [h2, hR₀]
    · have hp : 0 ≤ C1 * (artinLSeriesCutOutInWeight β r + 1) * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) := by positivity
      have h0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, h0]
  have hPolynomialMembership := FamilyOperations.actInProof_7 injectiveInProof_13 gcdCondition (by norm_num) htposImpl (R := R₀') (R' := R₀)
    (ξ := fun i => setoidInProof (β := β) (some (onePointZMod_3 i)) Q₀ (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (adjoinMembership_3 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
    (y := fun i => setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) s.y)) hValueNeZero_21 hCoeffCondition hCoeffConditionEqValuationSubring
  have hPowEqBy_537 : sc.T ^ hHrr_3 ≤ (Q₀ : ℝ) := by
    have h1 : sc.T ^ hHrr_3 ≤ sc.T ^ (100 + 10 * |hHrr_3| + 20 * C1) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hLogEqBy_113
    have h2 : (q' : ℝ) ≤ Q x₀ := by nlinarith only [realInProof_98 x₀, hcoordEach_2, hCastPosIdentity_2]
    linarith [hHcoordEachIdentity_2 x₀]
  have argumentInProof_6 := hI (Q := FixMemMvPolynomialSymplecticGroup) (Q' := Q₀) (R₀ := R₀') hN hHrr s.hAddBound_3 s.hLe_24 s.hValueEqZero_3 s.hSubringIdentityIdentity
    hHrr_5 hPowEqBy_537 (hUBound_6.trans hLogIdentity_145) (elimInProof_181.trans hUS) hqInProof (by linarith) hPowEqBy_475 hPowEqBy_781 adjoinMembership_3 J₀
  have hL := FamilyOperations.actInProof_3 hPolynomialMembership argumentInProof_6
  have hκ : toFunToLex (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) ≤ 2 * ResidueFamilyEstimates.oneInProof sc 7 := by
    have h1 := ArtinLSeries.ShiftedCoefficientFamilies.RpowAddRpowLeRpowTheory.powLeS0 coefficientNormInProof
    have h2 : sc.T ^ (-(9 / 8) : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
      unfold ResidueFamilyEstimates.oneInProof
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith
  have hu : 100 / ((Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ≥0) : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
    rw [htrImpl]
    refine le_trans ?_ (RpowNegOneStopTheory.unfoldRpowNegOneLe coefficientNormInProof)
    rw [div_le_iff₀ hBMembershipEqLtOfLtOfLe, le_inv_mul_iff₀ hT0Impl]
    nlinarith only [integerInProof_19, hTBound_2, hT0Impl]
  have hvImpl : (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 7 :=
    (inv_anti₀ hT0Impl hEqInProof_37).trans (RpowNegOneStopTheory.unfoldRpowNegOneLe coefficientNormInProof)
  have hs1' : 1 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := hsq ▸ hs1
  have key := RpowNegOneStopTheory.sumEqCard (hHrr_3 := hHrr_3) hs1' hValueNonneg (hErrBound 1) (RpowNegOneStopTheory.analyticAtBound coefficientNormInProof (by norm_num))
    (hErrBound 5) (RpowNegOneStopTheory.analyticAtBound coefficientNormInProof (by norm_num)) (hErrBound 6) (RpowNegOneStopTheory.analyticAtBound coefficientNormInProof (by norm_num)) hκ hu
    (inv_nonneg.2 hBMembershipEqLtOfLtOfLe.le) hvImpl (mul_nonneg hN.hValuePos_2.le (Real.sqrt_nonneg (r * Θ)))
    (Real.sqrt_nonneg ((artinLSeriesCutOutInWeight β r : ℝ) + 1)) hONonneg_2 hLtOfLtOfLeIdentity_21 hNormEqLtOfLtOfLe.le
  have hL2 := FamilyOperations.actInProof hL (le_trans (le_of_eq (by rw [← hsq]; ring)) key)
  rw [hsq] at hL2
  have hfin := ResidueFamilyEstimates.actInProof_5 hT hcWImpl (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (Q₀ := fun _ => Q₀) (Q := Q)
    (fun _ => (hLogEqLogLeLog_4.trans elimInProof_181).trans hUT) J₀ hL2 realInProof_98 hPowIdentity_481 J
  refine FamilyOperations.actInProof hfin (le_of_eq ?_)
  ring

end ArtinLSeries.CutOutInWeightImpl
