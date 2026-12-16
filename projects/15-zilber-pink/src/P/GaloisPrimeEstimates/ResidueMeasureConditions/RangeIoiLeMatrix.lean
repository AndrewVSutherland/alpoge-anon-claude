module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistGt2
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.MatrixMaxBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistGt
public import P.GaloisResidueFamilies.DepthFamilyDistances.AddLtOne
import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.HcsSetIntegralNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem rangeIoiLeMatrix_2 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) (hc : w.algebraMapInProof ≤ sc.T) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (B : FamElimInrDepNilData)
    (hB : radius (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -rangeIoi_2 sc.n a - 100 * sc.e * sc.T ^ 2 ≤ conePairing (J.Y X) (B.existsCharZeroIsAlgClosed w.W) := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hEBound : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  have hLeTransIdentity_11 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith)
  have hE1Bound : sc.e ≤ 1 := by linarith
  have hnn : radius (B.existsCharZeroIsAlgClosed w.W) = radius (B.top w.W) :=
    (matrixIdentity_21 (FamElimInrDepNilData.topInProof (W := w.W) B)).1
  have hN : radius (B.existsCharZeroIsAlgClosed w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := valueNonneg (B.top w.W)
    nlinarith
  have inlInr : 0 ≤ radius (B.existsCharZeroIsAlgClosed w.W) := valueNonneg _
  have hFa := algebraMapInProof_14 w B coefficientNormInProof he hE1Bound hN
  have hInrEqEval := J.approx X hX
  have hM := J.distGt_3 w hX B
  have hMapInjectiveDistinct : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hcTImpl : w.algebraMapInProof ≤ sc.T := hc
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.cardLeAlgebraMap hcTImpl
  have hSmoothHypersurfacesEqIdx := HcsSetIntegralNonnegTheory.addLtOne (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct le_rfl
    hT0Impl.le le_rfl (by linarith [w.cardPos.le, w.cardLeAlgebraMap]) hcTImpl (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hSPos : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have hUnivGtCard := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.algebraMapInProof * (sc.T + 1) +
      w.algebraMapInProof * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.powLeMatrix_2 hInrEqEval hFa he hS1 hS2 hK0 sc.ω J.subalgebraInProof_10 hM hUnivGtCard
  have h8Impl : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have frameInProof_11 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  rw [h8Impl] at key
  have hM0Impl : 0 ≤ rangeIoi_2 sc.n a := by
    unfold rangeIoi_2
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hA0Impl : 0 ≤ radius (J.Y X) := valueNonneg _
  have hA : radius (J.Y X) ≤ 2 * √sc.T := J.filterLeB w hX
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hT0Impl.le
  have hValueNeZero_23 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hHcone : √sc.T ≤ sc.T / 10 := by nlinarith
  have hMle : rangeIoi_2 sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.matrixMaxBound w hc hX
    have hHLeAdd : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (expIdentity w.D q)) := ZeroFreeHalfPlane.logBound_3 hX.1
      rw [w.cardIdentity_3, Nat.cast_pow, Real.log_pow] at h1
      exact h1.trans J.hCardBound
    have hAddBound_16 : radius (entropyFiltration w.W X) ^ 2 = H X := radius_sq_entropyFiltration_eq_entropy hX.1
    have hFinitePlace : radius (entropyFiltration w.W X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : conePairing (J.Y X) (entropyFiltration w.W X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (conePairing (J.Y X) (entropyFiltration w.W X))
      have hcs' := matrixLeMul (J.Y X) (entropyFiltration w.W X)
      have hprodImpl : radius (J.Y X) * radius (entropyFiltration w.W X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA hFinitePlace (valueNonneg _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have hmarkedImpl : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_2 sc.n a) with hs_defImpl
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2Impl : s ^ 2 = (radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_2 sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [hM0Impl]))
  have hEquivIdentity : s ≤ 2 * sc.T := by
    have hPowEqPowLePowLeft : (radius (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, hE1Bound]) 2
    have hWithZeroIdentity_2 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : radius (B.existsCharZeroIsAlgClosed w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ inlInr hN 2
    have h9Impl : (radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_2 sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have hTT : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [hPowEqPowLePowLeft, hWithZeroIdentity_2, hN2, hMle, hHcone]
    rw [hs_defImpl, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h9Impl
  have hexpImpl : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have hs2' : s ^ 2 = radius (J.Y X) ^ 2 + 2 * (radius (J.Y X) * sc.e) + sc.e * sc.e +
      radius (B.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_2 sc.n a := by rw [hs2Impl]; ring
  have h1 : radius (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hEquivIdentity he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hLeTransIdentity_11 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hHcone he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left coefficientNormInProof hT0Impl.le; linarith) he.le
    linarith
  have h6Impl : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left coefficientNormInProof he.le
    linarith
  have hMulEqMulNonneg_2 : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, hexpImpl, hs2', h1, h2, h3, h4, h5, h6Impl, hMulEqMulNonneg_2, e1, e2]


end ZeroFreeHalfPlane.Field.QuantitativeImpl.HcsSetIntegralNonnegTheory
