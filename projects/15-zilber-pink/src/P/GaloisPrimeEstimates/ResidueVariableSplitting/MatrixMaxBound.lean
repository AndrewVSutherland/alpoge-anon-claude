module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ZModBound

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

set_option maxHeartbeats 800000 in
theorem PairMemDomUpperData.AtTopMeasureCondition.matrixMaxBound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) :
    |conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry X) - rangeIoi_2 sc.n a| ≤ 100 * sc.e * sc.T := by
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
  have logInProof_150 : Real.log q ≤ sc.T := J.hCardBound
  have hH : H X = Real.log q := by rw [IsUniformLocal.H hX, ZMod.card]
  have hMap_2 : radius (entropyFiltration w.A.toGaussianGeometry X) ^ 2 = Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q := by rw [← hMap_2]; positivity
  have hA0Impl : 0 ≤ radius (J.Y X) := valueNonneg _
  have hA : radius (J.Y X) ≤ 2 * √sc.T := J.filterLeB w hX
  have hM0Impl : 0 ≤ rangeIoi_2 sc.n a := by
    unfold rangeIoi_2
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have hMulEqBy_19 : 4 * sc.e / sc.T ≤ sc.e / 25 := by
    rw [div_le_div_iff₀ hT0Impl (by norm_num)]; nlinarith
  have hN : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
  obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists _ hN (by linarith)
  obtain ⟨E, h1, hE⟩ := J.zModBound_3 w hX hP hQ
  have hResEqCard_2 : radius (entropyFiltration (w.A.res P) X) ^ 2 = Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
  have hResIdentity_4 : radius (entropyFiltration (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [hResEqCard_2]; exact logInProof_150))
  have hred := ArithmeticGaussianGeometry.matrixBound_4 P (J.Y X) (entropyFiltration w.A.toGaussianGeometry X)
  rw [resIdentity_4 P hX.1, matrixIdentity (w.A.reduceFiltration P (J.Y X))] at hred
  have homogeneousComponentMemMove := matrixLeDist (entropyFiltration (w.A.res P) X) (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E)
  have hprodImpl : radius (entropyFiltration (w.A.res P) X) * dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul hResIdentity_4 h1 dist_nonneg (by positivity)
  have hMatrixNonneg : (radius (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) hMulEqBy_19 (by positivity) (by positivity)
  have hAbsLeIdentity_5 := abs_le.mp hE
  have hBernoulliEqBernoulli'EqZeroOfOdd : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hHcone he.le
  have hVAddEqB : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have hMulEqMulNonneg_2 : 0 ≤ sc.e * sc.T := by positivity
  have hLogBound_50 : conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry X) ≤ rangeIoi_2 sc.n a + 100 * sc.e * sc.T := by
    linarith only [hred, homogeneousComponentMemMove, hprodImpl, hAbsLeIdentity_5.2, hMatrixNonneg, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB, hMulEqMulNonneg_2]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm X) →
      dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E) ≤ sc.e) →
      dist (w.A.reduceFiltration P (J.Y X)) (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry X)) ≤ sc.e +
        √((radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
          2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
          2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    obtain ⟨E, h1, hE⟩ := J.zModBound_3 w hX hP hQ
    rw [resIdentity_4 P hX.1]
    have hResEqCard : radius (entropyFiltration (w.A.res P) X) ^ 2 = Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
    have hnc : radius (w.coneImpl P sc.n a E) ≤ radius (J.Y X) + sc.e := by
      have htriImpl := dist_triangle (w.coneImpl P sc.n a E) (w.A.reduceFiltration P (J.Y X)) 0
      have h1Impl : dist (w.coneImpl P sc.n a E) (w.A.reduceFiltration P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
      have hr : radius (w.A.reduceFiltration P (J.Y X)) = radius (J.Y X) := ArithmeticGaussianGeometry.resIdentity_3 P _
      have hc0 : radius (w.coneImpl P sc.n a E) = dist (w.coneImpl P sc.n a E) 0 := rfl
      have hr0 : radius (w.A.reduceFiltration P (J.Y X)) = dist (w.A.reduceFiltration P (J.Y X)) 0 := rfl
      linarith
    have hc0 := valueNonneg (w.coneImpl P sc.n a E)
    have hAbsLeIdentity_5 := abs_le.mp hE
    rw [matrixIdentity] at hAbsLeIdentity_5
    have hDistLeLam : dist (w.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) X) ^ 2 ≤
        (radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
          2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [integrableOnEqIoi, hResEqCard]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) hDistLeLam⟩
    calc dist (w.A.reduceFiltration P (J.Y X)) (entropyFiltration (w.A.res P) X)
        ≤ dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E) + dist (w.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) X) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le hDistLeLam)
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have hR0Impl := (hcone P hP hQ).2
  have hH2 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact logInProof_150
  have hFa := algebraMapInProof_9 w hX.1 hsTImpl he hE1Bound hH2
  rw [hsq] at hFa
  have hInrEqEval := J.approx X hX
  have hMapInjectiveDistinct : 0 ≤ 10 * sc.T / sc.e := by positivity
  have hPowBound_92 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have hAddBound_33 : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have hSmoothHypersurfacesEqIdx := powLtOne (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct hPowBound_92
    (by positivity) hAddBound_33 rfl rfl
  have hUnivGtCard := (by linarith only [hSmoothHypersurfacesEqIdx, hLeTransIdentity_11] : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hMapInjectiveDistinct, hE1Bound]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hE1Bound, hIndepGt, hT]
  have hSPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hMapInjectiveDistinct, hIndepGt, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.powLeMatrix_2 hInrEqEval hFa he hS1 hS2 hK0 sc.ω hM hUnivGtCard
  have h8Impl : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have frameInProof_11 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  rw [h8Impl, hMap_2] at key
  have hs2Impl := Real.sq_sqrt hR0Impl
  have hs0 := Real.sqrt_nonneg ((radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
    2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)))
  have hPowEqPowLePowLeft : (radius (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, hE1Bound]) 2
  have hWithZeroIdentity_2 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have hPowEqPowLeOfLeOne_2 : (2 * √sc.T + 1) * (sc.e / 25) ≤ 1 := by
    have h1Impl : 2 * √sc.T + 1 ≤ sc.T := by linarith only [hHcone, hT]
    have h2' : sc.e / 25 ≤ 1 / sc.T := by linarith only [he1, he]
    calc (2 * √sc.T + 1) * (sc.e / 25) ≤ sc.T * (1 / sc.T) :=
          mul_le_mul h1Impl h2' (by positivity) hT0Impl.le
      _ = 1 := by field_simp
  have h9Impl : (radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have hPowEqMul_3 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [hPowEqMul_3]
    linarith only [hPowEqPowLePowLeft, hWithZeroIdentity_2, hMatrixNonneg, hPowEqPowLeOfLeOne_2, logInProof_150, hM0Impl, hHcone, hT]
  have hEquivIdentity : √((radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h9Impl
  have hexpImpl : (sc.e + √((radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hs2' : √((radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = radius (J.Y X) ^ 2 + 2 * (radius (J.Y X) * sc.e) + sc.e * sc.e + Real.log q -
      2 * rangeIoi_2 sc.n a + 2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [hs2Impl]; ring
  have hb1 : radius (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((radius (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hEquivIdentity he.le
  have realInProof_35 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hLeTransIdentity_11 he.le
  have hlowerImpl : rangeIoi_2 sc.n a - 100 * sc.e * sc.T ≤ conePairing (J.Y X) (entropyFiltration w.A.toGaussianGeometry X) := by
    linarith only [key, hexpImpl, hs2', hb1, hb2, realInProof_35, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB, hMatrixNonneg, hMulEqMulNonneg_2]
  rw [abs_le]
  constructor
  · linarith only [hlowerImpl]
  · linarith only [hLogBound_50]

end ZeroFreeHalfPlane
