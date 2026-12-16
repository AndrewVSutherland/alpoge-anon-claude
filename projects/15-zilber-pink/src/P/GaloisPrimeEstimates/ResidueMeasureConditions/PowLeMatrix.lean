module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistGt2
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.CubeModMod
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ZModBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.MatrixMaxBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistGt
public import P.GaloisResidueFamilies.DepthFamilyDistances.AddLtOne
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RangeIoiLeMatrix
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.AtTopMeasureCondition.matrixInProof_235 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) (hc : w.algebraMapInProof ≤ sc.T) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    |conePairing (J.Y X) (entropyFiltration w.W X) - rangeIoi_2 sc.n a| ≤ 100 * sc.e * sc.T := by
  exact J.matrixMaxBound w hc hX

theorem PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) (hc : w.algebraMapInProof ≤ sc.T) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ conePairing (J.Y X) (entropyFiltration w.W Z) := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have hEBound : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  have hLeTransIdentity_11 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith)
  have hE1Bound : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hT0Impl.le
  have hValueNeZero_23 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hsTImpl : 1 ≤ √sc.T := by linarith
  have hHcone : √sc.T ≤ sc.T / 10 := by nlinarith
  have hN2 : H Z ≤ √sc.T ^ 2 := by rw [hsq]; exact hH
  have hFa := algebraMapInProof_9 w hZImpl hsTImpl he hE1Bound hN2
  rw [hsq] at hFa
  have hInrEqEval := J.approx X hX
  have hM := J.distGt_2 w hX hZImpl
  have hMapInjectiveDistinct : 0 ≤ 10 * sc.T / sc.e := by positivity
  have hPowBound_92 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have hcTImpl : w.algebraMapInProof ≤ sc.T := hc
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.cardLeAlgebraMap hcTImpl
  have hsT' : √sc.T ≤ sc.T := by nlinarith
  have hSmoothHypersurfacesEqIdx := HcsSetIntegralNonnegTheory.addLtOne (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct hPowBound_92
    (Real.sqrt_nonneg _) hsT' (by linarith [w.cardPos.le, w.cardLeAlgebraMap]) hcTImpl (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hSPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have hUnivGtCard := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.algebraMapInProof * (√sc.T + 1) +
      w.algebraMapInProof * (sc.G + 10 * sc.T / sc.e + 2) * (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.powLeMatrix_2 hInrEqEval hFa he hS1 hS2 hK0 sc.ω J.subalgebraInProof_10 hM hUnivGtCard
  have h8Impl : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have frameInProof_11 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  have hMap_2 : radius (entropyFiltration w.W Z) ^ 2 = H Z := radius_sq_entropyFiltration_eq_entropy hZImpl
  rw [h8Impl, hMap_2] at key
  have hA0Impl : 0 ≤ radius (J.Y X) := valueNonneg _
  have hA : radius (J.Y X) ≤ 2 * √sc.T := J.filterLeB w hX
  have hH0 : 0 ≤ H Z := by rw [← hMap_2]; positivity
  have hs2Impl : √((radius (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 = (radius (J.Y X) + sc.e) ^ 2 + H Z :=
    Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √((radius (J.Y X) + sc.e) ^ 2 + H Z) := Real.sqrt_nonneg _
  have hPowEqPowLePowLeft : (radius (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, hE1Bound]) 2
  have hWithZeroIdentity_2 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have hEquivIdentity : √((radius (J.Y X) + sc.e) ^ 2 + H Z) ≤ 3 * √sc.T := by
    have h9Impl : (radius (J.Y X) + sc.e) ^ 2 + H Z ≤ (3 * √sc.T) ^ 2 := by
      have hPowEqMul_3 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
        have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
        rw [this, hsq]
      rw [hPowEqMul_3]
      linarith only [hPowEqPowLePowLeft, hWithZeroIdentity_2, hH, hHcone, hT]
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h9Impl
  have hexpImpl : (sc.e + √((radius (J.Y X) + sc.e) ^ 2 + H Z) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((radius (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 + 28 * (√((radius (J.Y X) + sc.e) ^ 2 + H Z) * sc.e) +
        196 * (sc.e * sc.e) := by ring
  have hs2' : √((radius (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 =
      radius (J.Y X) ^ 2 + 2 * (radius (J.Y X) * sc.e) + sc.e * sc.e + H Z := by rw [hs2Impl]; ring
  have h1 : radius (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : √((radius (J.Y X) + sc.e) ^ 2 + H Z) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hEquivIdentity he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hLeTransIdentity_11 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hHcone he.le
  have h5 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have hMulEqMulNonneg_2 : 0 ≤ sc.e * sc.T := by positivity
  linarith only [key, hexpImpl, hs2', h1, h2, h3, h4, h5, hMulEqMulNonneg_2]

theorem PairMemDomUpperData.AtTopMeasureCondition.powLeMatrix_3 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) (hc : w.algebraMapInProof ≤ sc.T) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (B : FamElimInrDepNilData)
    (hB : radius (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -rangeIoi_2 sc.n a - 100 * sc.e * sc.T ^ 2 ≤ conePairing (J.Y X) (B.existsCharZeroIsAlgClosed w.W) := by
  exact HcsSetIntegralNonnegTheory.rangeIoiLeMatrix_2 w J hc hX B hB

end ZeroFreeHalfPlane.Field.QuantitativeImpl
