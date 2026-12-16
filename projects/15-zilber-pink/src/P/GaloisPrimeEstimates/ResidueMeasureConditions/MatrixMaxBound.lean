module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ZModBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistGt2
public import P.GaloisResidueFamilies.DepthFamilyDistances.AddLtOne
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixMaxBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData}

set_option maxHeartbeats 800000 in
theorem AtTopMeasureCondition.matrixMaxBound {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) (hc : w.algebraMapInProof ≤ sc.T) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    |conePairing (J.Y X) (entropyFiltration w.W X) - rangeIoi_2 sc.n a| ≤ 100 * sc.e * sc.T := by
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
  have logInProof_150 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := J.hCardBound
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [IsUniformLocal.H hX, w.cardIdentity_3, Nat.cast_pow, Real.log_pow]
  have hMap_2 : radius (entropyFiltration w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
  have hLogEqLogNonneg_4 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← hMap_2]; positivity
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
  have hSp : P ∈ w.submoduleAddSubmonoid := J.subalgebraInProof_10 hP
  obtain ⟨E, h1, hE⟩ := J.zModBound_3 w hX hP hQ
  have hResEqCard_2 : radius (entropyFiltration (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
  have hResIdentity_4 : radius (entropyFiltration (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [hResEqCard_2]; exact logInProof_150))
  have hred : conePairing (J.Y X) (entropyFiltration w.W X) ≤ conePairing (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (entropyFiltration w.W X)) := by
    rw [w.polynomialIdentityIffValuation hSp, w.polynomialIdentityIffValuation hSp]; exact ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.matrixBound_4 _ _ _
  rw [w.polynomialIdentityEqRes_2 hSp hX.1, matrixIdentity (w.polynomialIdentity P (J.Y X))] at hred
  have homogeneousComponentMemMove := matrixLeDist (entropyFiltration (w.A.res P) X) (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E)
  have hprodImpl : radius (entropyFiltration (w.A.res P) X) * dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul hResIdentity_4 h1 dist_nonneg (by positivity)
  have hMatrixNonneg : (radius (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) hMulEqBy_19 (by positivity) (by positivity)
  have hAbsLeIdentity_5 := abs_le.mp hE
  have hBernoulliEqBernoulli'EqZeroOfOdd : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hHcone he.le
  have hVAddEqB : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have hMulEqMulNonneg_2 : 0 ≤ sc.e * sc.T := by positivity
  have hLogBound_50 : conePairing (J.Y X) (entropyFiltration w.W X) ≤ rangeIoi_2 sc.n a + 100 * sc.e * sc.T := by
    linarith only [hred, homogeneousComponentMemMove, hprodImpl, hAbsLeIdentity_5.2, hMatrixNonneg, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB, hMulEqMulNonneg_2]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (w.submoduleInProof_5 β X) →
      dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) ≤ sc.e) →
      dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (entropyFiltration w.W X)) ≤ sc.e +
        √((radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
          2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
          2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.submoduleAddSubmonoid := J.subalgebraInProof_10 hP
    obtain ⟨E, h1, hE⟩ := J.zModBound_3 w hX hP hQ
    rw [w.polynomialIdentityEqRes_2 hSp hX.1]
    have hResEqCard : radius (entropyFiltration (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [radius_sq_entropyFiltration_eq_entropy hX.1, hH]
    have hnc : radius (w.derivationInProof.coneImpl P sc.n a E) ≤ radius (J.Y X) + sc.e := by
      have htriImpl := dist_triangle (w.derivationInProof.coneImpl P sc.n a E) (w.polynomialIdentity P (J.Y X)) 0
      have hr : radius (w.polynomialIdentity P (J.Y X)) = radius (J.Y X) := (w.polynomialIdentityIdentity_4 hSp _).2
      have h2 : dist (w.derivationInProof.coneImpl P sc.n a E) (w.polynomialIdentity P (J.Y X)) + dist (w.polynomialIdentity P (J.Y X)) 0 ≤
          sc.e + radius (J.Y X) :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : radius (w.derivationInProof.coneImpl P sc.n a E) ≤ sc.e + radius (J.Y X) := htriImpl.trans h2
      linarith
    have hc0 := valueNonneg (w.derivationInProof.coneImpl P sc.n a E)
    have hAbsLeIdentity_5 := abs_le.mp hE
    have hcomm : conePairing (w.derivationInProof.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) X) =
        conePairing (entropyFiltration (w.A.res P) X) (w.derivationInProof.coneImpl P sc.n a E) := matrixIdentity _ _
    have hDLtQ : dist (w.derivationInProof.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) X) ^ 2 = radius (w.derivationInProof.coneImpl P sc.n a E) ^ 2 +
        radius (entropyFiltration (w.A.res P) X) ^ 2 - 2 * conePairing (w.derivationInProof.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) X) := integrableOnEqIoi _ _
    have hDistLeLam : dist (w.derivationInProof.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) X) ^ 2 ≤
        (radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
          2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [hDLtQ, hResEqCard, hcomm]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) hDistLeLam⟩
    calc dist (w.polynomialIdentity P (J.Y X)) (entropyFiltration (w.A.res P) X)
        ≤ dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) + dist (w.derivationInProof.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) X) :=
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
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.cardLeAlgebraMap hc
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.algebraMapInProof := le_trans hd0Impl w.cardLeAlgebraMap
  have hSmoothHypersurfacesEqIdx := ZeroFreeHalfPlane.Field.QuantitativeImpl.HcsSetIntegralNonnegTheory.addLtOne (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT hIndepGt he he1 sc.hPowBound hMapInjectiveDistinct hPowBound_92
    (Real.sqrt_nonneg _) (by linarith only [hHcone, hT]) hc0 hc hd0Impl hdT rfl rfl
  have hUnivGtCard := (by linarith only [hSmoothHypersurfacesEqIdx, hLeTransIdentity_11] : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.algebraMapInProof * (√sc.T + 1) +
      w.algebraMapInProof * (sc.G + 10 * sc.T / sc.e + 2) * (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) /
      (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hMapInjectiveDistinct, hE1Bound]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hE1Bound, hIndepGt, hT]
  have hSPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hMapInjectiveDistinct, hIndepGt, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.powLeMatrix_2 hInrEqEval hFa he hS1 hS2 hK0 sc.ω J.subalgebraInProof_10 hM hUnivGtCard
  have h8Impl : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have frameInProof_11 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ frameInProof_11]]
    exact Real.sqrt_sq he.le
  rw [h8Impl, hMap_2] at key
  have hs2Impl := Real.sq_sqrt hR0Impl
  have hs0 := Real.sqrt_nonneg ((radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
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
  have h9Impl : (radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have hPowEqMul_3 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [hPowEqMul_3]
    linarith only [hPowEqPowLePowLeft, hWithZeroIdentity_2, hMatrixNonneg, hPowEqPowLeOfLeOne_2, logInProof_150, hM0Impl, hHcone, hT]
  have hEquivIdentity : √((radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h9Impl
  have hexpImpl : (sc.e + √((radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hs2' : √((radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = radius (J.Y X) ^ 2 + 2 * (radius (J.Y X) * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * rangeIoi_2 sc.n a + 2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [hs2Impl]; ring
  have hb1 : radius (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((radius (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * rangeIoi_2 sc.n a +
      2 * ((radius (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hEquivIdentity he.le
  have realInProof_35 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hLeTransIdentity_11 he.le
  have hlowerImpl : rangeIoi_2 sc.n a - 100 * sc.e * sc.T ≤ conePairing (J.Y X) (entropyFiltration w.W X) := by
    linarith only [key, hexpImpl, hs2', hb1, hb2, realInProof_35, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB, hMatrixNonneg, hMulEqMulNonneg_2]
  rw [abs_le]
  constructor
  · linarith only [hlowerImpl]
  · linarith only [hLogBound_50]

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
