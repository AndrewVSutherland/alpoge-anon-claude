module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.ResidueBoxProfiles.SqrtDistanceBounds.PowLeMatrix
public import P.ResidueBoxProfiles.SqrtDistanceBounds.DistLeSqrt
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition2
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition6
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition
public import P.ResidueBoxProfiles.SqrtDistanceBounds.Split
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroCondition3
public import P.ResidueBoxProfiles.SqrtDistanceBounds.IndepFunGt
public import P.ResidueBoxProfiles.SqrtDistanceBounds.SqrtBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

def ElimNeZeroCondition_3 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ →
    sc.T ^ C * elimInProof_9 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log elimInProof_9 → envInProof ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
        ∀ (v : Fin 3) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
          IsUniformLocal (fun o => (B' o, Z o)) →
            radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o))) ^ 2 - C * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ conePairing (((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z) ⊞₂ (entropyFiltration w.A.toGaussianGeometry B')) ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o)))

set_option maxHeartbeats 800000 in
theorem algebraMapSublatticeSub : ElimNeZeroCondition_3 := by
  obtain ⟨algebraMapInProof, hL⟩ := EnvBoxTheory_2.envSubfieldIdentity_2
  obtain ⟨cS, sublatticeSub, hS⟩ := EnvBoxTheory_2.mvPolynomialDvdAeval
  obtain ⟨cN, subringConditionYPairCondition, hMatrixBound_9⟩ := EnvBoxTheory_2.filterLeDist_2
  obtain ⟨cBImpl, CardBoxCondition, hB⟩ := EnvBoxTheory_2.normLeEval
  refine ⟨max (max algebraMapInProof cS) (max (max cN cBImpl) 2000),
    max 10 (|subringConditionYPairCondition| + 14 * Real.sqrt |CardBoxCondition| + 3 * Real.sqrt |CardBoxCondition| * |sublatticeSub|), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ hN hR hOneLeMul_3 hq₁ hQ hY hl₁ hl₂ wrapInProof boxAnti elimInProof_180 lamBoundCBound
    J ζ hζ v B' Z hU
  have injectiveAlgebraMap_25 := hR.mono ((le_max_left algebraMapInProof cS).trans (le_max_left _ _))
  have hRS := hR.mono ((le_max_right algebraMapInProof cS).trans (le_max_left _ _))
  have commuteInProof_56 := hR.mono ((le_max_left cN cBImpl).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hAlgebraMapMemO := hR.mono ((le_max_right cN cBImpl).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hMaxEqLeMaxRight_7 : 2000 ≤ max (max algebraMapInProof cS) (max (max cN cBImpl) 2000) := (le_max_right _ 2000).trans (le_max_right _ _)
  set K : ℝ := |subringConditionYPairCondition| + 14 * Real.sqrt |CardBoxCondition| + 3 * Real.sqrt |CardBoxCondition| * |sublatticeSub| with hK
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hMdefImpl
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hMle : M ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hCardLePow
  have hM0Impl : 0 ≤ M := Nat.cast_nonneg _
  have hUS : US ≤ sc.T ^ (1 / 1000 : ℝ) := hR.hUSLePow
  have hPowEqLeTrans_32 : sc.T ^ 2 ≤ h :=
    le_trans (pow_le_pow_right₀ coefficientNormInProof (le_trans (by norm_num) hMaxEqLeMaxRight_7)) hR.env.maxBound
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hPowEqLeTrans_32
  have hLogLeS_3 : 0 ≤ Real.log h := Real.log_nonneg hh1Impl
  have hf : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ _)]))
      (one_le_pow₀ coefficientNormInProof)
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hElimEqPosOfNeZero : (0 : ℝ) < elimInProof_9 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne elimInProof_9)
  have hLeTransIdentity_37 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) hOneLeMul_3
  have hLogIdentity_400 : Real.log FixMemMvPolynomialSymplecticGroup ≤ US := by linarith
  have logInProof_156 : Real.log Q ≤ US := (Real.log_le_log hQPos hLeTransIdentity_37).trans hLogIdentity_400
  obtain ⟨Q₂, realInProof_114, Q₃, i₁, i₂, i₃, hQ₂, elimInProof_179, hEnv_6, hScale_8, hLogEqLogLeLog_3, hLogIdentity_168, hEnv_7, ⟨J₂⟩, ⟨submoduleMvPolynomial⟩⟩ :=
    hL hN injectiveAlgebraMap_25 hOneLeMul_3 hl₁ hl₂ lamBoundCBound
  obtain ⟨A, hAU⟩ := EnvBoxTheory_2.indepFunGt (Q₂ := Q₂) B' Z hU
  have hPosOfNeZeroIdentity_4 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hPosOfNeZeroIdentity_8 : (0 : ℝ) < realInProof_114 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne realInProof_114)
  have hLeTransIdentity_136 : (Q₂ : ℝ) ≤ realInProof_114 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) elimInProof_179
  have hLogLePow_25 : Real.log realInProof_114 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogEqLogNonneg_139 : 0 ≤ Real.log realInProof_114 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne realInProof_114))
  have hLogLePow_20 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log hPosOfNeZeroIdentity_4 hLeTransIdentity_136).trans hLogLePow_25
  have hLogLePow_24 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ) := hEnv_7.trans hUS
  have hMapSubLeIdentity : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    calc (Q : ℝ) * sc.T ^ 4 = sc.T ^ 2 * sc.T ^ 2 * Q := by ring
      _ ≤ h * sc.T ^ 2 * Q := by gcongr
      _ ≤ Q₂ := hQ₂
  set C : ℝ := max 10 K with hCdef
  have hAddNonneg_4 : (10 : ℝ) ≤ C := le_max_left _ _
  have hTsubC : (1 : ℝ) ≤ sc.T ^ C := Real.one_le_rpow coefficientNormInProof (by linarith)
  have hElimEqLeTrans : (elimInProof_9 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hTsubC) hQ
  have hLogLePow_14 : M ≤ sc.T ^ C := hMle.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by linarith))
  have hElimEqLeTrans_2 : M * elimInProof_9 ≤ Q := le_trans (mul_le_mul_of_nonneg_right hLogLePow_14 (Nat.cast_nonneg _)) hQ
  have realInProof_71 := EnvBoxTheory_2.valuationLeOne_9 hMaxEqLeMaxRight_7 hN hR
  have hOrdNonneg := EnvBoxTheory_2.distLeSqrt_10 hscImpl hN.hOneLeR realInProof_71 hMle J₂ submoduleMvPolynomial ζ hζ hScale_8 hLogLePow_24 hEnv_6 hLogLePow_25 hLogLePow_20 hq₁
    hMapSubLeIdentity hElimEqLeTrans hElimEqLeTrans_2 v A B' Z hAU
  have depInProof_133 := hS hN hRS hOneLeMul_3 elimInProof_179 hY hQ₂ hl₁ hLogIdentity_400 hLogEqLogLeLog_3 hLogIdentity_168 J J₂ v A B' Z hAU
  have hNo := hMatrixBound_9 hN commuteInProof_56 hOneLeMul_3 elimInProof_179 hY hQ₂ hl₁ hLogIdentity_400 hLogEqLogLeLog_3 hLogIdentity_168 J J₂ v A B' Z hAU
  have hBd := hB hN hAlgebraMapMemO elimInProof_179 hLogEqLogLeLog_3 hLogIdentity_168 logInProof_156 wrapInProof lamBoundCBound J₂ ζ hζ v A B' Z hAU
  have hSp := EnvBoxTheory_2.split (setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
    (setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)) (setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
    A B' Z hAU
  have hC := EnvBoxTheory_2.powLeMatrix_32 _ _ _ _ le_rfl le_rfl hSp.1 hSp.2.1 hSp.2.2.1 hSp.2.2.2
  have e5 := EnvBoxTheory_2.valueNonneg_13 sc 5
  have hκ₁ : toFunToLex (sc.T ^ (-3 : ℝ)) (M * Real.log realInProof_114) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    refine EnvBoxTheory_2.leTransPowLePowRightLe_4 hscImpl (by positivity)
      (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)) (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add hT0Impl]
      exact (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul hMle hLogLePow_25 hLogEqLogNonneg_139 (by positivity)).trans e
  have hτ₂ : M * elimInProof_9 / Q ≤ sc.T ^ (-2 : ℝ) := by
    rw [div_le_iff₀ hQPos]
    have e1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C := by
      rw [← Real.rpow_add hT0Impl]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by linarith)
    calc M * elimInProof_9 ≤ sc.T ^ (1 / 1000 : ℝ) * elimInProof_9 := mul_le_mul_of_nonneg_right hMle (Nat.cast_nonneg _)
      _ ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C * elimInProof_9 := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
      _ = sc.T ^ (-2 : ℝ) * (sc.T ^ C * elimInProof_9) := by ring
      _ ≤ sc.T ^ (-2 : ℝ) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hκ₂ : toFunToLex (M * elimInProof_9 / Q) (M * Real.log realInProof_114) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    refine EnvBoxTheory_2.leTransPowLePowRightLe_4 hscImpl (by positivity) hτ₂ (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add hT0Impl]
      exact (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul hMle hLogLePow_25 hLogEqLogNonneg_139 (by positivity)).trans e
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; have := hN.hOneLeR; omega
    exact_mod_cast this
  have hErrEqMulLeMulOfNonnegRight : ResidueFamilyEstimates.oneInProof sc 5 / (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 := div_le_self e5 algebraMapInProof_148
  have hSqrtIdentity_7 : ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M ≤ ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (EnvBoxTheory_2.unfoldRpowLeRpowOfExponentLeLe sc) (Real.sqrt_nonneg _)
  have t1 : 2 * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M ≤ 2 * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt M := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hSqrtIdentity_7 (by norm_num)
  have t2 : 8 * toFunToLex (sc.T ^ (-3 : ℝ)) (M * Real.log realInProof_114) ≤ 8 * ResidueFamilyEstimates.oneInProof sc 5 :=
    mul_le_mul_of_nonneg_left hκ₁ (by norm_num)
  have t3Impl : 2 * ResidueFamilyEstimates.oneInProof sc 5 / (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ 2 * ResidueFamilyEstimates.oneInProof sc 5 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hErrEqMulLeMulOfNonnegRight (by norm_num)
  have univPiFinset : 2 * toFunToLex (M * elimInProof_9 / Q) (M * Real.log realInProof_114) ≤ 2 * ResidueFamilyEstimates.oneInProof sc 5 :=
    mul_le_mul_of_nonneg_left hκ₂ (by norm_num)
  have traceInProof_6 : 2 * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt M + 8 * ResidueFamilyEstimates.oneInProof sc 5 + 2 * ResidueFamilyEstimates.oneInProof sc 5 + 2 * ResidueFamilyEstimates.oneInProof sc 5 =
      2 * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt M + 12 * ResidueFamilyEstimates.oneInProof sc 5 := by ring
  have hδ := hOrdNonneg.trans ((add_le_add (add_le_add (add_le_add t1 t2) t3Impl) univPiFinset).trans traceInProof_6.le)
  have hA := EnvBoxTheory_2.xLeSqrt (valueNonneg _) hT0Impl.le hM0Impl hBd.1
  have hX := EnvBoxTheory_2.xLeSqrt (valueNonneg _) hT0Impl.le hM0Impl hBd.2.1
  have hF := EnvBoxTheory_2.xLeSqrt (valueNonneg _) hT0Impl.le hM0Impl hBd.2.2
  have hP := (ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.spanLeCard ((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A)
    ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B')).trans
    (add_le_add le_rfl (ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.spanLeCard ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z)
      (entropyFiltration w.A.toGaussianGeometry B')))
  have hε := depInProof_133.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self sublatticeSub) e5)
    (Real.sqrt_nonneg M))
  have hfin := EnvBoxTheory_2.sqrtBound_3 hC hNo (valueNonneg _) hA (valueNonneg _) (by linarith) dist_nonneg hδ dist_nonneg hε
    (by positivity) e5 (EnvBoxTheory_2.powBoundInProof_883 sc) hM0Impl (ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.nBound_12 _)
  have hKC : K * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M ≤ C * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hM0Impl
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory
