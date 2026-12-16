module
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistGt2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NatCastZmodValCore
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ZModBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixMaxBound
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt
import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistGt
import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.AtTopMeasureCondition.matrixInProof_235 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    |conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry X) - rangeIoi_2 sc.n a| ≤ 100 * sc.e * sc.T :=
  J.matrixMaxBound w hX

theorem PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) {X : MixedSampleSpace → ZMod q}
    (hX : IsUniformLocal X) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry Z) := by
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
  have hAddBound_33 : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have hSmoothHypersurfacesEqIdx := powLtOne (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct hPowBound_92
    (by positivity) hAddBound_33 rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hSPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have hUnivGtCard := (by linarith : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.powLeMatrix_2 hInrEqEval hFa he hS1 hS2 hK0 sc.ω hM hUnivGtCard
  have h8Impl : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have frameInProof_11 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  have hMap_2 : radius (entropyFiltration w.A.toGaussianGeometry Z) ^ 2 = H Z := radius_sq_entropyFiltration_eq_entropy hZImpl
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

set_option maxHeartbeats 800000 in
theorem PairMemDomUpperData.AtTopMeasureCondition.powLeMatrix_3 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) {X : MixedSampleSpace → ZMod q}
    (hX : IsUniformLocal X) (B : FamElimInrDepNilData) (hB : radius (B.top w.A.toGaussianGeometry) ^ 2 ≤ sc.T ^ 2) :
    -rangeIoi_2 sc.n a - 100 * sc.e * sc.T ^ 2 ≤ conePairing (J.Y X) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hEBound : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  have hLeTransIdentity_11 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith)
  have hE1Bound : sc.e ≤ 1 := by linarith
  have hnn : radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = radius (B.top w.A.toGaussianGeometry) :=
    (matrixIdentity_21 (FamElimInrDepNilData.topInProof (W := w.A.toGaussianGeometry) B)).1
  have hN : radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ≤ sc.T := by
    rw [hnn]
    have h0 := valueNonneg (B.top w.A.toGaussianGeometry)
    nlinarith
  have inlInr : 0 ≤ radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := valueNonneg _
  have hFa := algebraMapInProof_14 w B coefficientNormInProof he hE1Bound hN
  have hInrEqEval := J.approx X hX
  have hM := J.distGt_3 w hX B
  have hMapInjectiveDistinct : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hSmoothHypersurfacesEqIdx := powLtOne (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct le_rfl
    (by positivity) (le_refl (2000 * (sc.T + 1))) rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hSPos : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have hUnivGtCard := (by linarith : sc.e + (sc.G + 2000 * (sc.T + 1) + 2000 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.powLeMatrix_2 hInrEqEval hFa he hS1 hS2 hK0 sc.ω hM hUnivGtCard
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
    have habs := J.matrixInProof_235 w hX
    have hHLeAdd : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (ZMod q)) := logBound_3 hX.1
      rw [ZMod.card] at h1
      exact h1.trans J.hCardBound
    have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry X) ^ 2 = H X := radius_sq_entropyFiltration_eq_entropy hX.1
    have hFinitePlace : radius (entropyFiltration w.A.toGaussianGeometry X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry X))
      have hcs' := matrixLeMul (J.Y X) (entropyFiltration w.A.toGaussianGeometry X)
      have hprodImpl : radius (J.Y X) * radius (entropyFiltration w.A.toGaussianGeometry X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA hFinitePlace (valueNonneg _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have hmarkedImpl : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 + 2 * rangeIoi_2 sc.n a) with hs_defImpl
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2Impl : s ^ 2 = (radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 + 2 * rangeIoi_2 sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [hM0Impl]))
  have hEquivIdentity : s ≤ 2 * sc.T := by
    have hPowEqPowLePowLeft : (radius (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, hE1Bound]) 2
    have hWithZeroIdentity_2 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ inlInr hN 2
    have h9Impl : (radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 + 2 * rangeIoi_2 sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have hTT : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [hPowEqPowLePowLeft, hWithZeroIdentity_2, hN2, hMle, hHcone]
    rw [hs_defImpl, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h9Impl
  have hexpImpl : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have hs2' : s ^ 2 = radius (J.Y X) ^ 2 + 2 * (radius (J.Y X) * sc.e) + sc.e * sc.e +
      radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 + 2 * rangeIoi_2 sc.n a := by rw [hs2Impl]; ring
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

end ZeroFreeHalfPlane
