import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial

def arithmeticInProof_44 (cm isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cm a N d + isAdicCompleteIdeal a N d * (cm a N d + 1)

section
variable {F : Type} [Field F] [NumberField F]

private theorem abcStatementNonneg_4 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem valueNonneg_381 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP P :=
  Finset.sum_nonneg fun _ _ => abcStatementNonneg_4 _

private theorem valueNonneg_331 (G : (subringInProof_4 F)[X]) : 0 ≤ supportCoeff_3 G :=
  Finset.sum_nonneg fun _ _ => valueNonneg_381 _

private theorem logNonneg_102 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private theorem logLeLam_5 (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) :
    1 + Real.log |(discr F : ℝ)| ≤ supportCoeffAbcStatement G α β lam := by
  unfold supportCoeffAbcStatement
  linarith [valueNonneg_331 G, abcStatementNonneg_4 α, abcStatementNonneg_4 β, valueNonneg_381 lam]

end

theorem lamLogNonneg {cm isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ} (hm : NumberFieldFinrankCondition_132 cm) (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal) :
    NumberFieldFinrankCondition_57 (arithmeticInProof_44 cm isAdicCompleteIdeal) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hClosedBallMembership := logLeLam_5 G α β lam
  have hL := logNonneg_102 F
  have hd1Impl : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos
  refine ⟨hd1Impl, by linarith, hClosedBallMembership, ?_⟩
  have hcmImpl : (0 : ℝ) ≤ cm a N d := Nat.cast_nonneg _
  have hcqImpl : (0 : ℝ) ≤ isAdicCompleteIdeal a N d := Nat.cast_nonneg _
  have hc1 : ((arithmeticInProof_44 cm isAdicCompleteIdeal a N d : ℕ) : ℝ) = cm a N d + isAdicCompleteIdeal a N d * (cm a N d + 1) := by
    unfold arithmeticInProof_44
    push_cast
    ring
  rcases hm a N d F hd G α β lam hD s t hst with finsuppSingle_53 |
    ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, s', t', hSubMemIdeal, hstrictPullback, rangeConst, hValueEqZero_28, hSumIdentity_3, hclImpl, h01Impl, h1t, oneLeExpExp, hlo, hupImpl, hw⟩
  · left
    rw [hc1]
    nlinarith [mul_nonneg (mul_nonneg hcqImpl (by linarith : (0 : ℝ) ≤ cm a N d + 1)) (by linarith : (0 : ℝ) ≤ supportCoeffAbcStatement G α β lam)]
  right
  generalize supportCoeffAbcStatement G α β lam = ratFuncSubmodule_2 at *
  have hXPos : 0 ≤ ratFuncSubmodule_2 := by linarith
  have hΛ : 0 ≤ (cm a N d : ℝ) * ratFuncSubmodule_2 := mul_nonneg hcmImpl hXPos
  obtain ⟨m0, z, hInrIdentity_3, hm0, hz, hScIdentity_5, hNormIdentity, hAlgebraMapDistinct_4, hz0Impl, hxz⟩ :=
    hq a N d F hd matrixSubmoduleZMod s' t' _ hΛ hD.a1 hD.N2 hSubMemIdeal rangeConst h01Impl h1t oneLeExpExp hw
  have hK : ((arithmeticInProof_44 cm isAdicCompleteIdeal a N d : ℕ) : ℝ) * ratFuncSubmodule_2 = cm a N d * ratFuncSubmodule_2 + isAdicCompleteIdeal a N d * (cm a N d + 1) * ratFuncSubmodule_2 := by
    rw [hc1]
    ring
  have hQ : (isAdicCompleteIdeal a N d : ℝ) * (1 + cm a N d * ratFuncSubmodule_2 + Real.log |(discr F : ℝ)|) ≤ isAdicCompleteIdeal a N d * (cm a N d + 1) * ratFuncSubmodule_2 := by
    have h : 1 + cm a N d * ratFuncSubmodule_2 + Real.log |(discr F : ℝ)| ≤ (cm a N d + 1) * ratFuncSubmodule_2 := by linarith
    calc (isAdicCompleteIdeal a N d : ℝ) * (1 + cm a N d * ratFuncSubmodule_2 + Real.log |(discr F : ℝ)|) ≤ isAdicCompleteIdeal a N d * ((cm a N d + 1) * ratFuncSubmodule_2) :=
          mul_le_mul_of_nonneg_left h hcqImpl
      _ = isAdicCompleteIdeal a N d * (cm a N d + 1) * ratFuncSubmodule_2 := by ring
  have hAevalGtElim : 0 ≤ (isAdicCompleteIdeal a N d : ℝ) * (cm a N d + 1) * ratFuncSubmodule_2 := mul_nonneg (mul_nonneg hcqImpl (by linarith)) hXPos
  have hArithmeticIdentity_27 : (cm a N d : ℝ) * ratFuncSubmodule_2 ≤ ((arithmeticInProof_44 cm isAdicCompleteIdeal a N d : ℕ) : ℝ) * ratFuncSubmodule_2 := by linarith
  have hCoeffMembership : (isAdicCompleteIdeal a N d : ℝ) * (1 + cm a N d * ratFuncSubmodule_2 + Real.log |(discr F : ℝ)|) ≤
      ((arithmeticInProof_44 cm isAdicCompleteIdeal a N d : ℕ) : ℝ) * ratFuncSubmodule_2 := by linarith
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, m0, z, hSubMemIdeal, hstrictPullback, fun i m => (rangeConst i m).trans hArithmeticIdentity_27, hValueEqZero_28.trans hArithmeticIdentity_27, hSumIdentity_3.trans hArithmeticIdentity_27,
    fun m => (hclImpl m).trans hArithmeticIdentity_27, hm0.trans hCoeffMembership, fun i => ⟨(hInrIdentity_3 i).1, fun m => ((hInrIdentity_3 i).2.1 m).trans hCoeffMembership, (hInrIdentity_3 i).2.2⟩,
    fun l => ?_, ?_, ?_, hAlgebraMapDistinct_4, hz0Impl, h01Impl, hxz⟩
  · have hwt : 0 ≤ wt a l := by fin_cases l <;> simp [wt]
    refine (hz l).trans (mul_le_mul_of_nonneg_left ?_ hwt)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hd0Impl) hScIdentity_5
    linarith
  · refine hNormIdentity.trans (mul_le_mul_of_nonneg_left ?_ hd0Impl)
    linarith

end Arithmetic.D
