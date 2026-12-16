import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace DepPrimesCondition_3

theorem powBoundInProof_442 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end DepPrimesCondition_3

open DepPrimesCondition_3 in
theorem depUnfold : DepConditionCondition_4 := by
  intro finishInProof_2 finishInProof_7 arithmeticCondition liouvilleInProof_15 liouvilleInProof_11 liouvilleInProof_16 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold LamMatrixCondition_2
  intro y e separableInProof_20 he mainInProof_3
  have hML : LowMidMonoBotData K := arithmeticCondition K hN
  obtain ⟨psumInProof, -, -⟩ := liouvilleInProof_15 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := psumInProof
  have withTopInProof_4 : K.S.SubmoduleFinrankBoundCondition_2 R.I (g • y) (2 * (radius y.shiftByNegFirstMoment + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (finishInProof_2 K.S R.F).sym R.I g y e (10 * K.π) _ 1 mainInProof_3
      (liouvilleInProof_11 K dep τ hN hS R q m g hoff)
  obtain ⟨hd1Impl, hd2Impl, hD3EqAdd⟩ := hN.depth
  have hFinrankEqFinrankPos : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hd1Impl
  have hAevalNeRightNeZeroOfMul : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hd2Impl
  have hNormEqMulLeMulOfNonnegRight : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hD3EqAdd
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := powBoundInProof_442 hN.starPos.le hFinrankEqFinrankPos
  have hs0 : 0 < √2 ^ K.j₀ := (hN.powStrictBound_2 21).trans_le hs
  have hZInProof := hML.mv g y separableInProof_20.1
  have hMain_2 : K.SubmoduleSubmoduleConditionCondition (g • y) := hZInProof.2.2.2.2 separableInProof_20
  have hY : 0 ≤ radius y.shiftByNegFirstMoment := valueNonneg _
  have hδ : 0 ≤ 2 * (radius y.shiftByNegFirstMoment + e) := by positivity
  have isLtInProof_6 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.ratFuncSubmodule := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.hLe_4; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (hd2Impl.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
      _ ≤ K.S.ratFuncSubmodule := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.valuePos_12.le (one_le_mul_of_one_le_of_one_le (hN.oneLeLam 10) hρ)
  have hmgImpl : K.S.lamBinEntropy ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.lamBinEntropy.trans (div_le_self hN.valuePos_3.le (hN.oneLeLam 60))).trans hN.low.2.2.1).trans hX
  have hLeTransIdentity_16 : 0 ≤ K.S.lamBinEntropy := by
    have := K.S.bGt.nonneg
    unfold SubReadSurjReadData.lamBinEntropy
    positivity
  have hMaxBound_2 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEntropy) ≤ K.S.TrdegOverCondition := by
    have hClosedBallMembership : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.valuePos_12.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.powStrictBound_2 42]) (hN.powLeF (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEntropy)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul hAevalNeRightNeZeroOfMul (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hClosedBallMembership
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.TrdegOverCondition := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 < K.S.card := by
    apply hN.xLtCard
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.powLeF (i := 2) (j := 10) (by norm_num)
      have a2 := hN.powLeF (i := 10) (j := 60) (by norm_num)
      have a3 := hN.oneLeLam 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.leMulOfOneLeLeftMulLeMulOfNonnegLe hN.lamBinEntropy_2.1 (by positivity)
    have e3Impl := mul_le_mul_of_nonneg_right e1 hN.valueNonneg_10
    linarith [hN.oneBound_22]
  have ha0 : 0 ≤ K.erImpl 11 * K.J := mul_nonneg (hN.valuePos_4 11).le hN.valuePos_3.le
  have ha1Impl : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.powStrictBound_2 10).le hN.lamStrictBound.le) hN.valuePos_3.le
  have ha' : 0 ≤ K.erImpl 60 * K.J := mul_nonneg (hN.valuePos_4 60).le hN.valuePos_3.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powStrictBound_2 60).le
  have main := finishInProof_7 K.S R.I _ _ _ _ _ _ (liouvilleInProof_16 K dep τ hN hS R q m hG) ha0 ha1Impl ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (radius y.shiftByNegFirstMoment + e)) e _
    hMain_2 isLtInProof_6 hMaxBound_2 withTopInProof_4 hδ he hcard
  simp only [hZInProof.2.1] at main
  have hvol : (A.natDegreeNeEval_2 q).integralIdentity (R.mvPolynomialEqAeval q m) = 0 :=
    ((A.natDegreeNeEval_2 q).integralIdentityIdentity ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hIntegralIdentityIdentity_2 : (A.natDegreeNeEval_2 q).integralIdentity (g • R.mvPolynomialEqAeval q m) = 0 := (A.integralIdentityIdentity_3 q g _).1.trans hvol
  have coefficientNormInProof : A.logInProof_2 q (g • R.mvPolynomialEqAeval q m) (g • y) = A.logInProof_2 q (R.mvPolynomialEqAeval q m) y :=
    (K.S.bGt.twist.inv q g (R.mvPolynomialEqAeval q m)).2 y separableInProof_20.1
  have hT2Impl := (K.S.bGt.twist.evalBoundInProof q (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) hIntegralIdentityIdentity_2 hvol).2.1 (g • y)
  rw [hZInProof.2.1, coefficientNormInProof] at hT2Impl
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.erImpl 11 * K.J := by
    have h1 := RealDepData.LamLowDepData.mulEqAdd_2 (K := K) 0
    have h2 := hN.powIdentity_4 (a := 2) (i := 11) (j := 13) rfl
    rw [RealDepData.LamLowDepData.lamIdentity_3] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.erImpl 13) * K.J := by rw [h1]; ring
      _ = 2 * K.erImpl 11 * K.J := by rw [h2]
  have homogeneousComponentMemMove : Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)) ≤
      2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment :=
    calc Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m))
        ≤ Real.log (q : ℕ) * (radius y.shiftByNegFirstMoment * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) differentiableOnEqExp
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.shiftByNegFirstMoment := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.shiftByNegFirstMoment :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogLeL
            (mul_nonneg (by positivity) hN.lamStrictBound.le)) hY
      _ = 2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by rw [hLe]
  have s1 : -A.logInProof_2 q (R.mvPolynomialEqAeval q m) y ≤
      -A.logInProof_2 q (R.mvPolynomialEqAeval q m) (g • y) + 2 * K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by
    have := (abs_le.1 hT2Impl).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hs_defImpl
  have hJY : 0 ≤ K.J * radius y.shiftByNegFirstMoment := mul_nonneg hN.valuePos_3.le hY
  have c0 : P / s ≤ K.erImpl 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left ha1Impl (hN.powStrictBound_2 21) hs
      _ = K.erImpl 11 * K.J := by
          rw [hP, RealDepData.LamLowDepData.lamIdentity_4]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.erImpl 60 * K.J) * radius y.shiftByNegFirstMoment ≤ K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by
    have g1 : (K.j₀ : ℝ) * K.erImpl 60 ≤ K.erImpl 11 :=
      calc (K.j₀ : ℝ) * K.erImpl 60 ≤ (K.Q : ℝ) ^ 2 * K.erImpl 60 :=
            mul_le_mul_of_nonneg_right hNormEqMulLeMulOfNonnegRight (hN.valuePos_4 60).le
        _ = K.erImpl 58 := hN.powIdentity_4 rfl
        _ ≤ K.erImpl 11 := hN.powLePowOfLeOneInvPosLe (by norm_num)
    calc (K.j₀ : ℝ) * (K.erImpl 60 * K.J) * radius y.shiftByNegFirstMoment = ((K.j₀ : ℝ) * K.erImpl 60) * (K.J * radius y.shiftByNegFirstMoment) := by
          ring
      _ ≤ K.erImpl 11 * (K.J * radius y.shiftByNegFirstMoment) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.erImpl 11 * K.J * radius y.shiftByNegFirstMoment := by ring
  have c2 : P * (2 * (2 * (radius y.shiftByNegFirstMoment + e)) / s + 2 * (e + K.S.algebraicIndependentEqZero)) =
      4 * (P / s) * radius y.shiftByNegFirstMoment + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.algebraicIndependentEqZero) := by ring
  have c3Impl : 4 * (P / s) * radius y.shiftByNegFirstMoment ≤ 4 * (K.erImpl 11 * K.J) * radius y.shiftByNegFirstMoment :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hMulEqBy_57 : K.erImpl 11 * K.J ≤ P := by
    rw [hP, RealDepData.LamLowDepData.lamIdentity_4, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.lamStrictBound.le hN.valuePos_3.le) (hN.oneLeLam 11)).trans
      (by nlinarith [hN.oneLeLam 10, mul_pos hN.lamStrictBound hN.valuePos_3])
  have ofNatCond : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have b1Impl := hN.powLeF (i := 10) (j := 11) (by norm_num)
    have b2Impl : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right b1Impl (mul_nonneg hN.lamStrictBound.le hN.valuePos_3.le)
      linarith
    linarith
  have ofNatCond_2 : P * K.S.algebraicIndependentEqZero ≤ K.erImpl 50 * K.J :=
    calc P * K.S.algebraicIndependentEqZero ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 ha1Impl
      _ = K.erImpl 50 * K.J := by
          rw [hP, RealDepData.LamLowDepData.lamIdentity_4]
          field_simp
  have dvdRflAlg : 8 * (K.erImpl 11 * K.J) * radius y.shiftByNegFirstMoment ≤ K.erImpl 10 * K.J * radius y.shiftByNegFirstMoment := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (i := 10) (j := 11) (by norm_num)) hN.valuePos_3.le
    linarith [ha0]
  have dvdRflMk : 2 * (K.erImpl 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.erImpl 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.erImpl 60 * K.J := by
      rw [RealDepData.LamLowDepData.lamIdentity_4, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.valuePos_3.le hN.lamBound_3)
        (hN.powStrictBound_2 60).le
    have f2 : K.erImpl 50 * K.J ≤ K.erImpl 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f3Impl : K.erImpl 60 * K.J ≤ K.erImpl 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f4 : 100 * (K.erImpl 41 * K.J) ≤ K.erImpl 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (by norm_num)) hN.valuePos_3.le
    have f5 : 0 ≤ K.erImpl 41 * K.J := mul_nonneg (hN.valuePos_4 41).le hN.valuePos_3.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

section
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n}

private theorem addLeLam (h : K.LamLowDepData) {ℓ N X₀ dstInProof : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hLe_97 : ℓ ≤ K.L) (hValuationIdentity_3 : 0 ≤ X₀) (hMulBound_39 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hValueNonneg_97 : 0 ≤ dstInProof) (hLamBound_9 : dstInProof ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.erImpl 50 * X₀ + K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50)) + 1) ≤
      N * ((K.erImpl 9 - 2 * K.erImpl 10) * K.lam * K.J) := by
  have hJImpl := h.valuePos_3
  have hlam := h.lamStrictBound
  have hQ := h.starPos
  have hL := h.valuePos_8
  have inlInr : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg inlInr (mul_nonneg hlam.le hJImpl.le)
  have hPowEqPowIdentity_2 : (K.Q : ℝ) ^ 8 * K.erImpl 50 = K.erImpl 42 :=
    h.powIdentity_4 (a := 8) (i := 42) (j := 50) (by norm_num)
  have hPowEqPowIdentity : (K.Q : ℝ) ^ 31 * K.erImpl 73 = K.erImpl 42 :=
    h.powIdentity_4 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.erImpl 60 = K.erImpl 73 * K.J := RealDepData.LamLowDepData.mulEqAdd_2 60
  have b₁ : ℓ * (N * K.erImpl 50 * X₀) ≤ K.erImpl 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hLe_97 hValuationIdentity_3).trans hMulBound_39
    calc ℓ * (N * K.erImpl 50 * X₀) = (N * K.erImpl 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.erImpl 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr (h.valuePos_4 50).le)
      _ = K.erImpl 42 * (N * (K.lam * K.J)) / 2 := by rw [← hPowEqPowIdentity_2]; ring
  have b₂ : ℓ * (K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50))) ≤ K.erImpl 42 * (N * (K.lam * K.J)) := by
    have hLamEqZeroLe : K.erImpl 50 ≤ K.lam := (h.powLePowOfLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
    have hinImpl : dstInProof + 2 * (N * K.erImpl 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hLamEqZeroLe inlInr
      linarith
    have hQ2Impl : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.powLeF (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.leTransOnePosLe_2]
    have relIndexInProof_2 := (h.valuePos_4 60).le
    have hLamIdentity_6 := (h.valuePos_4 73).le
    calc ℓ * (K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50)))
        ≤ K.L * (K.erImpl 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left hinImpl relIndexInProof_2)
            (mul_nonneg relIndexInProof_2 (add_nonneg hValueNonneg_97
              (mul_nonneg zero_le_two (mul_nonneg inlInr (h.valuePos_4 50).le)))) hL.le
      _ = (K.erImpl 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.erImpl 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.erImpl 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.erImpl 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Impl hLamIdentity_6) hP
      _ = K.erImpl 42 * (N * (K.lam * K.J)) := by rw [← hPowEqPowIdentity]; ring
  have b₃ : ℓ ≤ K.erImpl 42 * (N * (K.lam * K.J)) := by
    have fieldRangeInProof_3 : K.L ≤ K.J := div_le_self hJImpl.le (h.oneLeLam 13)
    have h1 : 1 ≤ K.erImpl 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.oneBound_7 (by norm_num)) hN) h.lamBound_3
    calc ℓ ≤ K.J := hLe_97.trans fieldRangeInProof_3
      _ ≤ (K.erImpl 42 * N * K.lam) * K.J := le_mul_of_one_le_left hJImpl.le h1
      _ = K.erImpl 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.erImpl 10 + 3 * K.erImpl 42 ≤ K.erImpl 9 := by
    have c₁ := h.mulBoundInProof_6 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.mulBoundInProof_6 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.powLePowOfLeOneInvPosLe (i := 9) (j := 41) (by norm_num)
    linarith [h.valuePos_4 9, h.valuePos_4 10, h.valuePos_4 42]
  have hMStrictBound_2 := mul_le_mul_of_nonneg_right hm hP
  have hLamEqMulNonneg : 0 ≤ K.erImpl 42 * (N * (K.lam * K.J)) := mul_nonneg (h.valuePos_4 42).le hP
  have hsplit : ℓ * (N * K.erImpl 50 * X₀ + K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50)) + 1) =
      ℓ * (N * K.erImpl 50 * X₀) + ℓ * (K.erImpl 60 * (dstInProof + 2 * (N * K.erImpl 50))) + ℓ := by ring
  have hgoal : N * ((K.erImpl 9 - 2 * K.erImpl 10) * K.lam * K.J) =
      K.erImpl 9 * (N * (K.lam * K.J)) - 2 * (K.erImpl 10 * (N * (K.lam * K.J))) := by ring
  have hResIdentity_2 : 2 * (K.erImpl 10 * (N * (K.lam * K.J))) + 3 * (K.erImpl 42 * (N * (K.lam * K.J))) ≤
      K.erImpl 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.erImpl 10 + 3 * K.erImpl 42) * (N * (K.lam * K.J)) =
        2 * (K.erImpl 10 * (N * (K.lam * K.J))) + 3 * (K.erImpl 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem depOneLt : DepConditionCondition_7 := by
  intro liouvilleInProof liouvilleInProof_4 liouvilleInProof_12 liouvilleInProof_26 liouvilleInProof_5 liouvilleInProof_3 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have ratFuncEqTop := liouvilleInProof K dep τ h hs
  have subInProof_11 := liouvilleInProof_4 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have differentiableOnEqExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hValueNonneg_25 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) differentiableOnEqExp
  have hLe_97 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.logDetEqMax.1])
  obtain ⟨a, hDst_5, hDst_2, hDst_4, hDst_3⟩ :=
    liouvilleInProof_12 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hDepIdentity_9 : K.subsemiringMvPolynomial R.Z (K.mvPolynomialIffEval (toLexInProof K dep)) a y (N * K.erImpl 50) 10 (K.Q ^ 10) :=
    liouvilleInProof_26 K h (algebraMapIdentity K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hElimGt.1 ratFuncEqTop.injectiveInProof_2 ratFuncEqTop.kind.2
      hDst_5 hDst_2 hy
  have evalEqZero_3 : K.S.FamImpl R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleInProof_5 K h).2 R.Z (logHeightLeFinrank_2 K dep) R.hElimGt ratFuncEqTop.card.1).1 (fun α => (ratFuncEqTop.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.powBoundInProof_13 (i := 10) (j := 59) (by norm_num)
    have h2 := h.oneLePow 10
    omega
  have dst := (liouvilleInProof_3 K h R.Z (K.mvPolynomialIffEval (toLexInProof K dep)) a (aevalEqCoeff K dep τ) y R.y₀ (N * K.erImpl 50) (K.erImpl 60)
    10 100 (K.Q ^ 10) 1 evalEqZero_3 hDepIdentity_9 R.depInProof_9 le_rfl (by norm_num) hc).2.1
  have limUnderAtTop := ((A.natDegreeNeEval_2 q).matrixEqDist y ((m : ℝ≥0) • R.y₀)).1
  rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast] at limUnderAtTop
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * conePairing y.shiftByNegFirstMoment R.y₀.shiftByNegFirstMoment) ≤
      Real.log ((q : ℕ) : ℝ) * (A.natDegreeNeEval_2 q).b y (R.mvPolynomialEqAeval q m) :=
    mul_le_mul_of_nonneg_left limUnderAtTop differentiableOnEqExp
  have hValuationIdentity_3 : 0 ≤ valuationLtOne K.S (aevalEqCoeff K dep τ) 0 := by unfold valuationLtOne; exact Real.sqrt_nonneg _
  have hValueNonneg_97 : 0 ≤ valuationLtOne K.S a 0 := by unfold valuationLtOne; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (singleIdentityLeD K.S (fun x => (a x : ℝ))
      (fun x => (aevalEqCoeff K dep τ x : ℝ)) - (N * K.erImpl 50 * valuationLtOne K.S (aevalEqCoeff K dep τ) 0 +
        K.erImpl 60 * (valuationLtOne K.S a 0 + 2 * (N * K.erImpl 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * conePairing y.shiftByNegFirstMoment R.y₀.shiftByNegFirstMoment :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hValueNonneg_25
  have hErrBound := addLeLam h (N := N) (Nat.one_le_cast.2 hN) hValueNonneg_25 hLe_97 hValuationIdentity_3 subInProof_11.all hValueNonneg_97 hDst_4
  linarith [hDst_3, hI, hb, hErrBound]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem locGt_3 {σ : Type} [Finite σ] (Z : σ → submoduleInProof_16) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (ResidueGeometry.Loc.productSubmodules hZImpl).comp f

private theorem submoduleIdentity_100 {σ τ : Type} (g : subgroupEquiv) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → submoduleInProof_16) :
    submoduleInProof_21 g (eNNRealIdentity φ Z) = eNNRealIdentity φ (submoduleInProof_21 g Z) :=
  rfl

theorem depHComp : DepConditionCondition_2 := by
  intro hDepIdentity_6 coeUnitOfCoprime shiftInProof_6 arithmeticCondition_170 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hzInProof_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCondition_216,
    dvdTrans_2, -, -, -, -, -⟩ := Arithmetic.E.arithmeticElimInr
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩, spanCondition_9, -⟩ := arithmeticCondition_170 K dep τ hN hS R q m hG
  have injectiveAlgebraMap_25 := hDepIdentity_6 K dep τ hN hS
  have hSLImpl := coeUnitOfCoprime K dep τ hN hS
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := hN.arithmeticOrder.1
  have iSupConstZero : SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : toLexInProof K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have modelCondition_11 : ∀ (β : FamElimInrDepNilData dep) (I : K.C), |((y (G.FamElimInrDepNilData.submatrixIdentity β) I : ℤ) : ℝ)| *
      Real.exp (logHeightLeFinrank_2 K dep (.inr (β, true)) + 2 * K.x * K.r + K.realInProof_2) ≤
        Real.exp (logHeightLeFinrank_2 K dep (.inr (β, false))) := by
    intro β I
    simp only [logHeightLeFinrank_2]
    calc |((y (G.FamElimInrDepNilData.submatrixIdentity β) I : ℤ) : ℝ)| * Real.exp (K.realInProof_2 + 2 * K.x * K.r + K.realInProof_2)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.realInProof_2 + 2 * K.x * K.r + K.realInProof_2) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.realInProof_2 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.realInProof_5 := Real.exp_le_exp.2 (by linarith [hN.logDetEqMax.1, hN.logDetEqMax.2.2.2.1])
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := ((shiftInProof_6 K hN).2 R.Z (logHeightLeFinrank_2 K dep) R.hElimGt injectiveAlgebraMap_25.card.1).2.2
    (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : toLexInProof K dep)) (fun β => .inr (β, true))
    (fun β => y (G.FamElimInrDepNilData.submatrixIdentity β)) iSupConstZero modelCondition_11
  have hW : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop R.Z) (eNNRealIdentity (depInProof_21 K dep y) R.Z) (K.π / 4) := hIntegralLtIndicator
  have hSubmoduleGtDep : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : DepMatrixCarrier K dep × K.C) (ω : MixedSampleSpace) => eNNRealIdentity (depInProof_21 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hzInProof_2 _ _ _ hW fun (x : DepMatrixCarrier K dep × K.C) v => v (.inl x.1, x.2)
  have hDepEqInl_4 : (fun (x : DepMatrixCarrier K dep × K.C) (ω : MixedSampleSpace) => eNNRealIdentity (depInProof_21 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hSLImpl.hDepEqInl_2 y _ x.1 x.2
  rw [hDepEqInl_4] at hSubmoduleGtDep
  have hWEqPolynomial : dist (subalgebraEqTop • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) ≤ m * (3 * K.erImpl 60) :=
    spanCondition_9 subalgebraEqTop (le_trans hSubmoduleGtDep (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3, ?_, ?_⟩
  ·
    have hdist : dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) ≤
        2 * dist (continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) + dist (subalgebraEqTop • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) := by
      calc dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)
          = dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) (continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) (subalgebraEqTop • R.mvPolynomialEqAeval q m) + dist (subalgebraEqTop • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) +
            dist (R.mvPolynomialEqAeval q m) (continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (continuousLinearMapProj_3 • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) + dist (subalgebraEqTop • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) := by
            rw [_root_.dist_smul, dist_comm (R.mvPolynomialEqAeval q m)]; ring
    have differentiableOnEqExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hLogBound_54 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
    have hJImpl := hN.valuePos_3
    have e11 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erImpl 11 * K.J := by
      have h1 : K.L * K.erImpl 0 = K.erImpl 13 * K.J := RealDepData.LamLowDepData.mulEqAdd_2 0
      have h2 : (K.Q : ℝ) ^ 2 * K.erImpl 13 = K.erImpl 11 := hN.powIdentity_4 rfl
      rw [RealDepData.LamLowDepData.lamIdentity_3] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.erImpl 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hPowEqPowIdentity : K.L * K.erImpl 60 = K.erImpl 73 * K.J := RealDepData.LamLowDepData.mulEqAdd_2 60
    have hLamIdentity_6 : K.erImpl 73 ≤ K.erImpl 11 := hN.powLePowOfLeOneInvPosLe (by norm_num)
    have h11Impl : 100 * K.erImpl 11 ≤ K.erImpl 10 := hN.mulBoundInProof_6 (by norm_num)
    have hValuePosIdentity_4 := hN.valuePos_4 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erImpl 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.starPos.le 2) hN.lamStrictBound.le))
        (mul_nonneg (by norm_num) (hN.valuePos_4 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.erImpl 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) differentiableOnEqExp
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erImpl 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erImpl 60) := mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.erImpl 11 + 3 * K.erImpl 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowIdentity
      _ ≤ K.erImpl 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJImpl.le
  ·
    have E1Impl : subalgebraMvPolynomial (submoduleInProof_21 continuousLinearMapProj_3 R.F) (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
        powNeZero (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algebraMapIdentity K dep τ x.1, x.2))
        (K.π / 4) :=
      hzInProof_2 _ _ _ hDep_6 fun (x : matrixInProof_2 dep × K.C) v => v (algebraMapIdentity K dep τ x.1, x.2)
    have hLocIdentity_4 : ∀ x, Loc (submoduleInProof_21 continuousLinearMapProj_3 R.F x) := fun x => (hZImpl _).locInProof continuousLinearMapProj_3
    have hLocGt_3 : ∀ x : matrixInProof_2 dep × K.C, Loc (fun ω : MixedSampleSpace =>
        powNeZero (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algebraMapIdentity K dep τ x.1, x.2)) :=
      fun x => locGt_3 R.Z hZImpl fun v =>
        powNeZero (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algebraMapIdentity K dep τ x.1, x.2)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocIdentity_4 hLocGt_3 E1Impl
    have SubPairwiseCondition : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
          powNeZero (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algebraMapIdentity K dep τ x.1, x.2)))
        (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
          powNeZero (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depInProof_21 K dep y fun α => R.Z α ω)
            (algebraMapIdentity K dep τ x.1, x.2)) (K.π / 4) :=
      hzInProof_2 _ _ _ hW fun (x : matrixInProof_2 dep × K.C) v =>
        powNeZero (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algebraMapIdentity K dep τ x.1, x.2)
    have FullCondition : (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
          powNeZero (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depInProof_21 K dep y fun α => R.Z α ω)
            (algebraMapIdentity K dep τ x.1, x.2)) =
        eNNRealIdentity (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l))
          (fun (x : matrixInProof_2 dep × K.C) (ω : MixedSampleSpace) =>
            powNeZero (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algebraMapIdentity K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (hSLImpl.hDepIdentity_4 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [FullCondition] at SubPairwiseCondition
    have E6 := hzInProof_2 _ _ _ (liftCondition_216 _ _ _ E1Impl) fun (x : matrixInProof_2 dep × K.C) v =>
      matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) v x
    have T : subalgebraMvPolynomial (submoduleInProof_21 subalgebraEqTop (submoduleInProof_21 continuousLinearMapProj_3 R.F))
        (eNNRealIdentity (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) (submoduleInProof_21 continuousLinearMapProj_3 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 SubPairwiseCondition) E6
    have hLocEqBy : ∀ x, Loc (submoduleInProof_21 subalgebraEqTop (submoduleInProof_21 continuousLinearMapProj_3 R.F) x) := fun x => ((hZImpl _).locInProof continuousLinearMapProj_3).locInProof subalgebraEqTop
    have hLocGtRangeInclusion : ∀ x, Loc (eNNRealIdentity (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l))
        (submoduleInProof_21 continuousLinearMapProj_3 R.F) x) := fun x =>
      locGt_3 (submoduleInProof_21 continuousLinearMapProj_3 R.F) hLocIdentity_4 fun v =>
        matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInclusion K τ l)) v x
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submoduleInProof_21 continuousLinearMapProj_3⁻¹ (submoduleInProof_21 continuousLinearMapProj_3 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submoduleInProof_21 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.F = submoduleInProof_21 continuousLinearMapProj_3⁻¹ (submoduleInProof_21 subalgebraEqTop (submoduleInProof_21 continuousLinearMapProj_3 R.F)) := by
      rw [hComp, hComp]
    rw [submoduleIdentity_100, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
