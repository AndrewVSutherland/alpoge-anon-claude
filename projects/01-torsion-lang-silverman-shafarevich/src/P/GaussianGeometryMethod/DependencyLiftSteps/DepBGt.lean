import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace DepCondition_9

theorem oneBound_65 (A : SubmoduleMaskElimMaskData) (T : A.M.Sub Unit) : radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := L2Filtration.rBound_2 hm (L2Filtration.ofLatticeElement T)
  have h₂ : radius (L2Filtration.ofLatticeElement T) ^ 2 ≤ 1 := (L2Filtration.powIdentity_5 T).trans_le ((L2Filtration.leTopOrdNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valueNonneg _)).1 h₂)

theorem mulLeMulOfNonnegRight_3 {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) {z : ι → K.C → ℤ} (hz : a.IntegralIdentityLogCondition z) :
    ExpLogCondition K a.q a.PrimrecConstCondition 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end DepCondition_9

open DepCondition_9

theorem depBGt : DepConditionCondition_18 := by
  intro finishInProof_2 arithmeticCondition liouvilleInProof_6 liouvilleInProof_10 A n ι _ _ K dep τ a hK hS V z x hz hx heightLeFinrank
  have bGt := arithmeticCondition K hK
  have existsUnivIdentityConvLhs := finishInProof_2 K.S a.F
  obtain ⟨injectiveWord, hdegImpl, hLevelFrame⟩ := liouvilleInProof_10 a hK hS V x hx heightLeFinrank
  have hEvalIdentity_23 : K.SubmoduleSubmoduleConditionCondition (((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) :=
    (bGt.ind 1 _ 0 injectiveWord hdegImpl hK.matrixZModEqPow (bGt.mono 0 1 0 bGt.zero zero_le_one)).1
  have algebraMapInProof_147 := bGt.mv (a.mv z)⁻¹ _ hEvalIdentity_23.1
  have hmid := algebraMapInProof_147.2.2.2.2 hEvalIdentity_23
  have hinv := ((liouvilleInProof_6 K).2 dep z 0).2.2.1
  have carrierInProof_18 := ((liouvilleInProof_6 K).2 dep (-z) 0).2.2.2.1.1
  have hIndepIdentity_12 : K.S.NatDegreeBoundedDegreeCondition_2 a.F (((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    existsUnivIdentityConvLhs.mono _ _ _ _ _ _ _ (hLevelFrame 1) le_rfl (by linarith [hK.arithmeticOrder.1])
      (mul_le_mul_of_nonneg_right (hK.relLe (by norm_num)) hK.valueNonneg_10)
  have hsh := existsUnivIdentityConvLhs.move (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (a.mv z) _ _ _ _ _ a.hElimGt.1
    (a.submoduleMatrixDep z (mulLeMulOfNonnegRight_3 a hz)) carrierInProof_18 hinv hIndepIdentity_12
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.natDegreeNeEval_2 a.q).integralIdentity (a.mv z • a.Λ) = 0 := (A.integralIdentityIdentity_3 a.q (a.mv z) a.Λ).1.trans a.integralIdentity
  have h₃ := K.S.bGt.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.bGt.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.matrixDep_2 z (x.eval V.val) =
      -A.logInProof_2 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) := by
    rw [← h₁]
    simp [DepPrimesMatrixDepData.matrixDep_2]
  have hn : radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)).shiftByNegFirstMoment ≤ 1 := by
    rw [algebraMapInProof_147.2.1, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3]
    simpa using oneBound_65 A (x.eval V.val)
  have hJImpl := hK.valuePos_3
  have e₁ : K.erImpl 10 * K.J * radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)).shiftByNegFirstMoment ≤
      K.erImpl 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.valuePos_4 10).le hJImpl.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.erImpl 4 * K.J := by
    have := hK.powStrictBound_2 15
    have := hK.powStrictBound_2 4
    simp only [RealDepData.erImpl, RealDepData.lam, Nat.cast_one]
    field_simp
  have e₃ : K.erImpl 10 + K.erImpl 4 + K.erImpl 40 ≤ K.erImpl 2 := by
    linarith [hK.powLePowOfLeOneInvPosLe (i := 3) (j := 10) (by norm_num), hK.powLePowOfLeOneInvPosLe (i := 3) (j := 4) (by norm_num),
      hK.powLePowOfLeOneInvPosLe (i := 3) (j := 40) (by norm_num), hK.mulBoundInProof_6 (i := 2) (j := 3) (by norm_num),
      hK.valuePos_4 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJImpl.le
  rw [hΨ]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
