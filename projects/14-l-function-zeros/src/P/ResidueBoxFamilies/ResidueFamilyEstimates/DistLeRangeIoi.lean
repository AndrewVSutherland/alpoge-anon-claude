module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MatrixLePow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}

theorem distLeRangeIoi_3 (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc q b) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    dist (J.Y X) (J'.Y X) ≤ √(rangeIoi_14 sc.n a b) + 20 * √(sc.e * sc.T) := by
  have h1 := J.rangeIoiLeMul w hX
  have h2 := J'.rangeIoiLeMul w hX
  have h3 := J.matrixLeDist_2 w J' hX
  have hd := integrableOnEqIoi (J.Y X) (J'.Y X)
  have he : 0 ≤ sc.e * sc.T := by have := sc.valuePos; have := sc.tEqLeSelfPowLe; positivity
  unfold rangeIoi_14
  set D := rangeIoi sc.n a a + rangeIoi sc.n b b - 2 * rangeIoi sc.n a b with hD
  have hsq : dist (J.Y X) (J'.Y X) ^ 2 ≤ D + 400 * (sc.e * sc.T) := by
    rw [hd, hD]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have hs2Impl := Real.sqrt_nonneg (sc.e * sc.T)
  have hEquivIdentity := Real.sq_sqrt he
  have hDle : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

theorem distLeRangeIoi {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc)
    (lab_2 : w.AtTopMeasureCondition sc Q a) (Jb : w.AtTopMeasureCondition sc Q b)
    (Jm : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + b))) {hMinGt : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + b))} (hPowEqOne : NeZeroSubmoduleZModData hMinGt)
    {ζ : NeZeroFamZModCellData w sc q a} {ζ' : NeZeroFamZModCellData w sc q b} (hζ : NeZeroSubmoduleZModData ζ)
    (hζ' : NeZeroSubmoduleZModData ζ') {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    dist (ζ.Y X) (ζ'.Y X) ≤ √(rangeIoi_14 sc.n a b) + √(2 / sc.T + oneInProof sc 2 ^ 2 / 50) := by
  have h1 := hζ.powEqFinrank X hX
  have h2 := hζ'.powEqFinrank X hX
  have h3 := matrixLePow_5 hQ hLogLePow_11 hT lab_2 Jb Jm hPowEqOne hζ hζ' hX
  have hd := integrableOnEqIoi (ζ.Y X) (ζ'.Y X)
  have hT : 0 < sc.T := by have := sc.tEqLeSelfPowLe; linarith
  have hc : 0 ≤ oneInProof sc 1 := by unfold oneInProof; positivity
  have he : 0 ≤ 2 / sc.T + oneInProof sc 2 ^ 2 / 50 := by positivity
  unfold rangeIoi_14
  set D := rangeIoi sc.n a a + rangeIoi sc.n b b - 2 * rangeIoi sc.n a b with hD
  set E := 2 / sc.T + oneInProof sc 2 ^ 2 / 50 with hE
  have hsq : dist (ζ.Y X) (ζ'.Y X) ^ 2 ≤ D + E := by
    rw [hd, hD, hE]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    have : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have hs2Impl := Real.sqrt_nonneg E
  have hEquivIdentity := Real.sq_sqrt he
  have hDle : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

end ArtinLSeries.ResidueFamilyEstimates
