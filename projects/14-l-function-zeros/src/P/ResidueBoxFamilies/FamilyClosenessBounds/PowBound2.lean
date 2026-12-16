module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem logBound_444 (hT : TendstoNhdsCondition sc) (J : w.AtTopMeasureCondition sc Q a) :
    rangeIoi sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [sc.logLe]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.logLe_2⟩
  exact (rangeIoiLeLog J.of_applyInProof.1 J.le_one hHahnSeriesIdentity hs).trans hT.2.1

theorem powBoundInProof_1442 (hT : TendstoNhdsCondition sc) : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
  Real.one_le_rpow (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)

theorem mulLeOne_28 (hT : TendstoNhdsCondition sc) : 100 * sc.e * sc.T ≤ 1 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have h2 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h3 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le]
    norm_cast
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := hT.2.2.trans (h2.trans h3.le)
  have hEBound : sc.e * sc.T ≤ sc.T⁻¹ := by
    calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he hT0Impl.le
      _ = sc.T⁻¹ := by field_simp
  have hinv : 100 * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hT0Impl]
    exact sc.tEqLeSelfPowLe
  nlinarith [hEBound, hinv]

theorem powBoundInProof_245 (hT : TendstoNhdsCondition sc) (J : w.AtTopMeasureCondition sc Q a) {X : MixedSampleSpace → ZMod Q} (hX : IsUniformLocal X) :
    radius (J.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w J hX)).2
  have hg := logBound_444 hT J
  have h1 := powBoundInProof_1442 hT
  have hmarkedImpl := mulLeOne_28 hT
  linarith

theorem powBoundInProof_494 (hT : TendstoNhdsCondition sc) (J : w.AtTopMeasureCondition sc Q a) {ζ : NeZeroFamZModCellData w sc q a} (hζ : NeZeroSubmoduleZModData ζ)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) : radius (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (hζ.powEqFinrank X hX)).2
  have hg := logBound_444 hT J
  have h1 := powBoundInProof_1442 hT
  have coefficientNormInProof : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]
    linarith [sc.tEqLeSelfPowLe]
  linarith

end ArtinLSeries.ResidueFamilyEstimates.LeOneAddRightTheory
