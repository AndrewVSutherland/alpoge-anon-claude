import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

theorem logLePow_20 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have differentiableOnEqExp : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left differentiableOnEqExp hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

theorem varArithmeticLattice : DepConditionCondition_17 := by
  intro varArithmetic lattice A d n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, hlip⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.pl q).integralIdentity (R.mvPolynomialEqAeval q m) = 0 := ((A.pl q).integralIdentityIdentity _ 0).2.1
  have t1 := varArithmetic.exact.t1
  have t2 := varArithmetic.exact.t2
  have t3Impl := varArithmetic.exact.t3Impl
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := (t3Impl A d q (R.mvPolynomialEqAeval q m) hvol).2 K.S.c₀ y z K.S.ratFuncSubmodule K.S.hA.box K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := logLePow_20 K.S.hA.nonneg K.S.one_le
    have hmgImpl := hK.lamBinEntropy
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hAevalIdentity_4⟩ := hg
    have hZImpl : submoduleInProof_21 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl :=
      funext fun x => ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hdisj.symm (R.dependsOnInl x)
    have edgeInProof_6 : subalgebraMvPolynomial (submoduleInProof_21 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [hZImpl]
      have h0 : subalgebraMvPolynomial (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 := by simp [subalgebraMvPolynomial, ResidueGeometry.eventProbability]
      exact h0.trans hK.arithmeticOrder.1.le
    have hd := hfix g edgeInProof_6
    have e1 := (t1 A d q g (g⁻¹ • R.mvPolynomialEqAeval q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (t2 A d q (g⁻¹ • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) ((A.integralIdentityIdentity_3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) = dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have logInProof_150 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
    have torsionPoints_2 : 0 ≤ K.erImpl 60 := (hK.valuePos_4 60).le
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hK.powLeF (i := 0) (j := 13) (by norm_num)
      have hL := hK.powIdentity_14
      have hLp := hK.valuePos_8
      have hPowEqMulLeMulOfNonnegRight_6 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.logDetEqMax.1]
    have hstepImpl : Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * dist (g⁻¹ • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)) ≤
        K.erImpl 60 * K.J * radius y.shiftByNegFirstMoment := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * (m * (3 * K.erImpl 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) logInProof_150
        _ = K.erImpl 60 * radius y.shiftByNegFirstMoment * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.erImpl 60 * radius y.shiftByNegFirstMoment * K.J := mul_le_mul_of_nonneg_left hMBound (mul_nonneg torsionPoints_2 hn)
        _ = K.erImpl 60 * K.J * radius y.shiftByNegFirstMoment := by ring
    have hsmImpl : g • y = A.toGaussianGeometry.actFiltration g y := rfl
    rw [hsmImpl, e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y hy
    have h4 := (t2 A d q (R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) hvol hvol).2.2.2.1 y hy.1
    have hn : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
    calc -logInProof_2 d q (R.mvPolynomialEqAeval q m) y ≤ Real.log ((q : ℕ) : ℝ) * dist (R.mvPolynomialEqAeval q m) L2Point.o * radius y.shiftByNegFirstMoment := h4
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J * radius y.shiftByNegFirstMoment := mul_le_mul_of_nonneg_right hlip hn

end Arithmetic.E.RuleSystemTransfer
