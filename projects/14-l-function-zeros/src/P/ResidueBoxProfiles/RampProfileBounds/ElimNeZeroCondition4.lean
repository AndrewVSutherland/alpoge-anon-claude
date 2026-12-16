module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition4
public import P.ResidueBoxProfiles.RampProfileBounds.ElimNeZeroCondition2
public import P.ResidueBoxProfiles.RationalPointProperty.PowLeMatrix
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold
public import P.ResidueBoxProfiles.RampProfileBounds.SumEqCard
public import P.ResidueBoxProfiles.SqrtDistanceBounds.SqrtBound
public import P.RationalPointApproximation.FamilyOperations.DistLeAdd3
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvToNNRealPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def ElimNeZeroCondition_12 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ →
    sc.T ^ C * elimInProof_9 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup →
    Real.log FixMemMvPolynomialSymplecticGroup + Real.log h + 40 * Real.log sc.T ≤ US → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → 2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₁ → zc ≤ Real.log elimInProof_9 → envInProof ≤ Real.log Q → Real.log q₁ ≤ z →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
        ∀ (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
          IsUniformLocal (fun o => (B' o, Z o)) →
            dist ((famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
                entropyFiltration w.A.toGaussianGeometry B')
              ((famBox_3 h elimInProof_9 R₀ (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤
              C * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))

theorem hCMaxMaxElim : ElimNeZeroCondition_12 := by
  obtain ⟨c₁, C₁, hL⟩ := hCMax_2
  obtain ⟨c₂, C₂, hI⟩ := ArrowProdEquivProdArrowCardPiTheory.maxElim_3
  obtain ⟨c₃, hR3⟩ := AuxHPosTheory.powLeMatrix_31
  refine ⟨max c₁ (max c₂ c₃) + 1,
    max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))),
    le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ R₀ hN hR hM1 hOneLeMul_3 hq₁ placeInProof_29 hτ hlAImpl elimInProof_187 hByIdentity_151
    hl2Impl hLogEqLogBound_3 hzco logInProof_156 hNormStrictBound hR₀ envInProof_2 J ζ hζ B' Z hBZ
  set K := max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))) with hK
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hMdefImpl
  have hE := hR.env
  have hPowEqBy : (10 : ℝ) ^ 5000 ≤ sc.T := hE.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hPowEqBy
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hR1 := ParWidthFactorialBoundTestData.mono ((le_max_left c₁ (max c₂ c₃)).trans (Nat.le_succ _)) hR
  have hR2Impl := ParWidthFactorialBoundTestData.mono (((le_max_left c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have hMonoIdentity_28 := ParWidthFactorialBoundTestData.mono (((le_max_right c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have hElimEqHC : ∀ C' : ℝ, C' ≤ K → sc.T ^ C' * elimInProof_9 ≤ Q := fun C' hC' =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hC') (Nat.cast_nonneg _)) placeInProof_29
  have hLeMaxLeftIdentity_31 : C₁ ≤ K := le_max_left _ _
  have hLeMaxLeftIdentity_36 : C₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hM0Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hOneLeSM : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hErrBound : ∀ k, 0 ≤ ResidueFamilyEstimates.oneInProof sc k := fun k => EnvBoxTheory.EnvBoxTheory_2.valueNonneg_13 sc k
  have h₀ : ∀ v : Fin 3, dist ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
        (fun o => zMod_2 (B' o) (Z o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
      ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤
      |C₁| * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M := fun v =>
    (hL hN hR1 hOneLeMul_3 hq₁ (hElimEqHC C₁ hLeMaxLeftIdentity_31) hτ hlAImpl elimInProof_187 hLogEqLogBound_3 hzco logInProof_156 hNormStrictBound J ζ hζ v B' Z hBZ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hErrBound 6)) (Real.sqrt_nonneg _))
  have h₁ := (hI hN hR2Impl hOneLeMul_3 (hElimEqHC C₂ hLeMaxLeftIdentity_36) hzco hτ hlAImpl hByIdentity_151 hl2Impl logInProof_156 hR₀ envInProof_2 J B' Z hBZ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) (hErrBound 7)) hM0Impl)
  have hLogEqBy_268 : Real.log q₁ ≤ US := by
    have a1 := hR.arithmeticAllDegreesFormLe
    have a2 := hR.hPowLeSide
    have a3 := Real.log_nonneg coefficientNormInProof
    have a4Impl : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
    linarith only [hNormStrictBound, a1, a2, a3, a4Impl]
  have hIR := hR3 (Q := Q) (elimInProof_9 := elimInProof_9) hN hMonoIdentity_28 hByIdentity_151 hLogEqBy_268 hR₀ J ζ hζ
  have intermediateFieldInProof_131 : sc.T ≤ h := by
    have a1 := hE.maxBound
    exact le_trans (le_self_pow₀ coefficientNormInProof (by omega)) a1
  have listHeightLog : 0 < h := lt_of_lt_of_le hT0Impl intermediateFieldInProof_131
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    have := hN.hOneLeR
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast this
  have hMulEqMulNonneg_3 : 0 < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
    unfold artinLSeriesCutOutInWeight_3
    positivity
  set t : ℝ≥0 := Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) with adicAbvAddLeMax_2
  have ht : 0 < t := Real.toNNReal_pos.mpr hMulEqMulNonneg_3
  have normAddLe : (t : ℝ) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := Real.coe_toNNReal _ hMulEqMulNonneg_3.le
  have htT : sc.T ≤ (t : ℝ) := by
    rw [normAddLe]
    unfold artinLSeriesCutOutInWeight_3
    nlinarith only [algebraMapInProof_148, listHeightLog, intermediateFieldInProof_131]
  have hc := ResidueFamilyEstimates.distLeAdd_23 (k := 3) (by norm_num) injectiveInProof_13 gcdCondition ht
    (fun i => setoidInProof (some (onePointZMod_3 i)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
    (fun i => setoidInProof (some (onePointZMod_3 i)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl))
    (fun p => zMod_2 p.1 p.2) BoxTileEstimates.boxGtZMod
    (mul_nonneg (mul_nonneg (abs_nonneg _) (hErrBound 6)) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hErrBound 5)) (fun i => (hIR i).1) (fun i => (hIR i).2) hBZ h₀ h₁
  have hCoefficientNormIdentity_12 := RpowNegOneStopTheory.analyticAtBound coefficientNormInProof (show 6 ≤ 8 by norm_num)
  have hPowIdentity_203 := RpowNegOneStopTheory.analyticAtBound coefficientNormInProof (show 5 ≤ 6 by norm_num)
  have hCoefficientNormIdentity_3 := RpowNegOneStopTheory.analyticAtBound coefficientNormInProof (show 5 ≤ 8 by norm_num)
  have subgroupInProof_18 : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hSqrtEqBy_44 : Real.sqrt (ResidueFamilyEstimates.oneInProof sc 7) ≤ ResidueFamilyEstimates.oneInProof sc 8 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hSqrtEqBy_46 : Real.sqrt (ResidueFamilyEstimates.oneInProof sc 6 * sc.T ^ (1 / 2000 : ℝ)) ≤ ResidueFamilyEstimates.oneInProof sc 8 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_add hT0Impl, Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have ht1Impl : 1 / (t : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 6 := (one_div_le_one_div_of_le hT0Impl htT).trans subgroupInProof_18
  have hZModEqBy_2 : IsUniformLocal B' := (indepIff.1 hBZ).1
  have hf : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := artinLSeriesCutOutInWeight β r)
    have b : (1 : ℝ) ≤ artinLSeriesCutOutInWeight β r + 1 := by
      have := (Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r)
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) (one_le_pow₀ coefficientNormInProof)
  have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hLeTransIdentity_37 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := le_trans (le_mul_of_one_le_left hAevalGtElim.le hf) hOneLeMul_3
  have hLogEqLogLeLog_52 : Real.log Q ≤ Real.log FixMemMvPolynomialSymplecticGroup := Real.log_le_log hAevalGtElim hLeTransIdentity_37
  have hcardB : (Fintype.card (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) : ℝ) = (Q : ℝ) ^ Fintype.card (SubringOrderExponentTestData Φ β r) := by
    rw [Fintype.card_pi]
    push_cast [ZMod.card, Finset.prod_const, Finset.card_univ]
    rfl
  have hH : H B' ≤ M * Real.log Q := by
    have := ZeroFreeHalfPlane.logBound_3 hZModEqBy_2.1
    rw [hcardB, Real.log_pow] at this
    exact this
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hPowLeMul_4 : radius (entropyFiltration w.A.toGaussianGeometry B') ^ 2 ≤ M * sc.T ^ (1 / 1000 : ℝ) := by
    rw [radius_sq_entropyFiltration_eq_entropy hZModEqBy_2.1]
    refine hH.trans (mul_le_mul_of_nonneg_left ?_ hM0Impl)
    have := Real.log_nonneg (show (1 : ℝ) ≤ FixMemMvPolynomialSymplecticGroup from le_trans (by exact_mod_cast NeZero.one_le) hLeTransIdentity_37)
    linarith only [hLogEqLogLeLog_52, hl2Impl, this]
  have hu : Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) = sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hv1 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry B') + 1 ≤ 2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ)) := by
    have a : radius (entropyFiltration w.A.toGaussianGeometry B') ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := by
      rw [← hu, ← Real.sqrt_mul hM0Impl]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hPowLeMul_4)
    have b : 1 ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hOneLeSM hv1
    linarith only [a, b]
  have hValueNonneg_88 : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry B') + 1 := by
    unfold ArithmeticProofFramework.RadialMetricAction.radius
    positivity
  have hA : |C₁| * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M + 4 * ResidueFamilyEstimates.oneInProof sc 5 + 1 / (t : ℝ) ≤
      (|C₁| + 5) * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M := by
    have i2Impl : ResidueFamilyEstimates.oneInProof sc 6 ≤ ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M := le_mul_of_one_le_right (hErrBound 6) hOneLeSM
    linarith only [i2Impl, hPowIdentity_203, ht1Impl]
  have hprodImpl : (|C₁| * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M + 4 * ResidueFamilyEstimates.oneInProof sc 5 + 1 / (t : ℝ)) *
      (radius (entropyFiltration w.A.toGaussianGeometry B') + 1) ≤
      (2 * (|C₁| + 5)) * M * (ResidueFamilyEstimates.oneInProof sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
    have p0 : 0 ≤ (|C₁| + 5) * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M :=
      mul_nonneg (mul_nonneg (by positivity) (hErrBound 6)) (Real.sqrt_nonneg _)
    calc _ ≤ ((|C₁| + 5) * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M) * (2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hA hAddBound_16 hValueNonneg_88 p0
      _ = 2 * (|C₁| + 5) * (Real.sqrt M * Real.sqrt M) * (ResidueFamilyEstimates.oneInProof sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hM0Impl]
  have hNNRealEqBy : Real.sqrt ((|C₁| * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M + 4 * ResidueFamilyEstimates.oneInProof sc 5 + 1 / (t : ℝ)) *
      (radius (entropyFiltration w.A.toGaussianGeometry B') + 1)) ≤ Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * ResidueFamilyEstimates.oneInProof sc 8 := by
    calc _ ≤ Real.sqrt ((2 * (|C₁| + 5)) * M * (ResidueFamilyEstimates.oneInProof sc 6 * sc.T ^ (1 / 2000 : ℝ))) := Real.sqrt_le_sqrt hprodImpl
      _ = Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * Real.sqrt (ResidueFamilyEstimates.oneInProof sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
          rw [Real.sqrt_mul (x := 2 * (|C₁| + 5) * M) (by positivity),
            Real.sqrt_mul (x := 2 * (|C₁| + 5)) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSqrtEqBy_46 (by positivity)
  have he1 : Real.sqrt (|C₂| * ResidueFamilyEstimates.oneInProof sc 7 * M) ≤ Real.sqrt |C₂| * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt M := by
    rw [Real.sqrt_mul (x := |C₂| * ResidueFamilyEstimates.oneInProof sc 7) (mul_nonneg (abs_nonneg _) (hErrBound 7)),
      Real.sqrt_mul (x := |C₂|) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrtEqBy_44 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have i0 : |C₁| * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M ≤ |C₁| * ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoefficientNormIdentity_12 (abs_nonneg _)) (Real.sqrt_nonneg _)
  have addBound_23 : ResidueFamilyEstimates.oneInProof sc 8 ≤ ResidueFamilyEstimates.oneInProof sc 8 * Real.sqrt M := le_mul_of_one_le_right (hErrBound 8) hOneLeSM
  have aevalPderiv_5 : 100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hzeroZMOD := mul_le_mul_of_nonneg_right aevalPderiv_5 (mul_nonneg (hErrBound 8) (Real.sqrt_nonneg M))
  refine hc.trans ?_
  linarith only [i0, he1, hNNRealEqBy, hCoefficientNormIdentity_3, hCoefficientNormIdentity_12, ht1Impl, addBound_23, hzeroZMOD]

end ArtinLSeries.CutOutInWeightImpl.EnvToNNRealPosTheory
