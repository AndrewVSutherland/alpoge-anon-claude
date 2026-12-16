module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.DistLeRangeIoi
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.RangeIoiIdentity
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.RangeIoiLeMatrix
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsNeZeroLog3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem powBoundInProof_1524 {T g v s p : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hg : g ≤ T ^ (1 / 1000 : ℝ))
    (hs : |s ^ 2 - g| ≤ 1 / T) (hv0Impl : 0 ≤ v)
    (hvImpl : v ≤ √g + √(2 / T + (T ^ (-((1 / 3 : ℝ) ^ 2))) ^ 2 / 50) + T ^ (-(1 / 20 : ℝ)))
    (hp : g - T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ p) :
    v ^ 2 + s ^ 2 - 2 * p ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
  have hPowIdentity_328 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have memComplSingletonIff_6 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hPowIdentity_328 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear hPowIdentity_328
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 2000 : ℝ) with hP
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  have ht0Impl : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have he0 : 0 ≤ e := by positivity
  have het : e ≤ t := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have ht1Impl : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hinv : 1 / T ≤ t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have httImpl : t ^ 2 ≤ t := by nlinarith
  have oneLeExpExp : √(2 / T + e ^ 2 / 50) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 2 / T = 2 * (1 / T) := by ring
    have he2Impl : e ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ he0 het 2
    nlinarith
  have hsg : √g ≤ P := by
    refine (Real.sqrt_le_sqrt hg).trans (le_of_eq ?_)
    rw [hP, Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have habs := abs_le.mp hs
  have powLePowIffRightOfLtOne : 0 < 1 / T := one_div_pos.mpr hT0Impl
  have hgg : √g ^ 2 ≤ g + 1 / T := by
    by_cases g0Impl : 0 ≤ g
    · rw [Real.sq_sqrt g0Impl]
      linarith
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      nlinarith [sq_nonneg s]
  have hv' : v ≤ √g + 3 * t := by linarith
  have h1 : v ^ 2 ≤ √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by
    calc v ^ 2 ≤ (√g + 3 * t) ^ 2 := pow_le_pow_left₀ hv0Impl hv' 2
      _ = √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by ring
  have h2 : √g * t ≤ P * t := mul_le_mul_of_nonneg_right hsg ht0Impl
  have h3 : t ≤ P * t := le_mul_of_one_le_left ht0Impl hP1
  have hsum : v ^ 2 + s ^ 2 - 2 * p ≤ 19 * (P * t) := by linarith
  have hEvalGtElim : 0 ≤ P * t := by positivity
  have hfin : T ^ (1 / 100 : ℝ) * (P * t) ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
    rw [hP, ht, ← Real.rpow_add hT0Impl, ← Real.rpow_add hT0Impl, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  nlinarith

theorem existsNeZeroLog_4 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, TendstoNhdsCondition sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AtTopMeasureCondition sc Q a) → Nonempty (w.AtTopMeasureCondition sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.AtTopMeasureCondition sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : NeZeroFamZModCellData w sc q' (fun m μ => min (a m μ) θ), NeZeroSubmoduleZModData ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.AtTopMeasureCondition sc Q₂ a) → Nonempty (w.AtTopMeasureCondition sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ lamInProof_89 : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), NeZeroSubmoduleZModData lamInProof_89) →
    ∀ {ζ : NeZeroFamZModCellData w sc q a} {hMinGt_3 : NeZeroFamZModCellData w sc q fun m μ => min (a m μ) θ}
      {minInProof_12 : NeZeroFamZModCellData w sc q fun m μ => a m μ - θ}, NeZeroSubmoduleZModData ζ → NeZeroSubmoduleZModData hMinGt_3 → NeZeroSubmoduleZModData minInProof_12 →
    CondSuccCondition (univCard θ ζ.toFamImpl) minInProof_12.toFamImpl (oneInProof sc 4) := by
  obtain ⟨c, hc⟩ := TsubEqZeroOfLeLeOneTheory.existsNeZeroLog_15
  refine ⟨c, ?_⟩
  rintro w sc q q' Q _ _ _ a θ hT hθ hdvd hq' hQ hLogLePow_11 ⟨lab_2⟩ ⟨Jb⟩ ⟨hSubGt_5⟩ hζ' Q₂ _ hQ₂ hLogLePow_18 ⟨hqLab⟩ ⟨hLamIdentity_37⟩ ⟨fromBlocksInProof⟩
    ⟨lamInProof_89, tmInProof⟩ ζ hMinGt_3 minInProof_12 hζ hValueNeZero_28 minInProof_13
  intro X hX
  have finsuppSingle_53 := hc (b := fun m μ => min (a m μ) θ) hT hθ (fun m μ => min_le_right _ _) hdvd hq' hQ hLogLePow_11 hQ₂
    hLogLePow_18 ⟨Jb⟩ ⟨hLamIdentity_37⟩ hζ' hValueNeZero_28 X hX
  have hlowImpl := TsubEqZeroOfLeLeOneTheory.rangeIoiLeMatrix_6 hT hθ hQ hLogLePow_11 hQ₂ hLogLePow_18 lab_2 hSubGt_5 hqLab hζ minInProof_13 hX
  have valuationAlgebraMap_5 : CondSuccCondition ζ.toFamImpl hMinGt_3.toFamImpl
      (√(rangeIoi_14 sc.n a fun m μ => min (a m μ) θ) + √(2 / sc.T + oneInProof sc 2 ^ 2 / 50)) :=
    fun Y hY => distLeRangeIoi hQ hLogLePow_11 hT lab_2 Jb fromBlocksInProof tmInProof hζ hValueNeZero_28 hY
  rw [TsubEqZeroOfLeLeOneTheory.rangeIoiIdentity_8 lab_2 θ] at valuationAlgebraMap_5
  have hCutEqMin := CondSuccCondition.univCard θ valuationAlgebraMap_5 X hX
  have hvImpl : radius ((univCard θ ζ.toFamImpl).Y X) ≤ √(rangeIoi sc.n (fun m μ => a m μ - θ) fun m μ => a m μ - θ) +
      √(2 / sc.T + oneInProof sc 2 ^ 2 / 50) + sc.T ^ (-(1 / 20 : ℝ)) := by
    have htriImpl : radius ((univCard θ ζ.toFamImpl).Y X) ≤ dist ((univCard θ ζ.toFamImpl).Y X) ((univCard θ hMinGt_3.toFamImpl).Y X) +
        radius ((univCard θ hMinGt_3.toFamImpl).Y X) := dist_triangle _ _ _
    linarith
  have hg : rangeIoi sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [sc.logLe]
    have hs : ∀ m μ, (fun m μ => a m μ - θ) m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(hSubGt_5.supp m μ h).1, lt_of_lt_of_le (hSubGt_5.supp m μ h).2 sc.logLe_2⟩
    exact (rangeIoiLeLog hSubGt_5.of_applyInProof.1 hSubGt_5.le_one hHahnSeriesIdentity hs).trans hT.2.1
  have hsq := powBoundInProof_1524 hT.1 hg (minInProof_13.powEqFinrank X hX) (valueNonneg _) hvImpl hlowImpl
  have hd : dist ((univCard θ ζ.toFamImpl).Y X) (minInProof_12.Y X) ^ 2 ≤ oneInProof sc 4 ^ 2 := by
    rw [integrableOnEqIoi]
    exact hsq
  have hd0Impl := dist_nonneg (x := (univCard θ ζ.toFamImpl).Y X) (y := minInProof_12.Y X)
  have he0 : 0 ≤ oneInProof sc 4 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  nlinarith

end ArtinLSeries.ResidueFamilyEstimates
