import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem oneBound_65 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (T : A.M.Sub Unit) :
    radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  have h₁ := L2Filtration.rBound_2 hm (L2Filtration.ofLatticeElement T)
  have h₂ : radius (L2Filtration.ofLatticeElement T) ^ 2 ≤ 1 := (L2Filtration.powIdentity_5 T).trans_le ((L2Filtration.leTopOrdNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valueNonneg _)).1 h₂)

theorem depBGt : DepConditionCondition_18 := by
  intro varArithmetic arithmeticCondition liouvilleInProof_72 liouvilleInProof_10
  intro A d n ι _ _ K dep τ a hK hS V z x hz hx heightLeFinrank
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, submoduleCondition_9, -⟩ := varArithmetic.cardBound
  have bGt := arithmeticCondition K hK
  obtain ⟨injectiveWord, hdegImpl, hLevelFrame⟩ := liouvilleInProof_10 a hK hS V x hx heightLeFinrank
  have hEvalIdentity_23 : K.SubmoduleSubmoduleConditionCondition (((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) :=
    (bGt.ind 1 _ 0 injectiveWord hdegImpl hK.matrixZModEqPow (bGt.mono 0 1 0 bGt.zero zero_le_one)).1
  have algebraMapInProof_147 := bGt.mv (a.mv z)⁻¹ _ hEvalIdentity_23.1
  have hmid := algebraMapInProof_147.2.2.2.2 hEvalIdentity_23
  have hIndepIdentity_12 : UnivFilterCondition.NatDegreeBoundedDegreeCondition_2 K.S a.F (((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    submoduleCondition_9 K.S a.F _ _ _ _ _ _ _ (hLevelFrame 1) le_rfl (by linarith [hK.arithmeticOrder.1])
      (mul_le_mul_of_nonneg_right (hK.relLe (by norm_num)) hK.valueNonneg_10)
  have hsh := liouvilleInProof_72 K.S a.F z (a.mv z) _ _ _ _ _ a.hElimGt.1 (a.submoduleMatrixDep z hz) hIndepIdentity_12
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.pl a.q).integralIdentity (a.mv z • a.Λ) = 0 := (A.integralIdentityIdentity_3 a.q (a.mv z) a.Λ).1.trans a.integralIdentity
  have h₃ := (varArithmetic.exact.t3Impl A d a.q (a.mv z • a.Λ) hvol).1 (x.eval V.val) ((1 : ℕ) : ℝ≥0)
  have h₁ := (varArithmetic.exact.t1 A d a.q (a.mv z) a.Λ).2.2.1 _ hmid.1
  have hgy : A.toGaussianGeometry.actFiltration (a.mv z) ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) =
      ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val) := smul_inv_smul (a.mv z) _
  rw [hgy, h₃] at h₁
  have hΨ : a.matrixDep_2 z (x.eval V.val) =
      -logInProof_2 d a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) := by
    rw [← h₁]
    simp [DepPrimesMatrixDepData.matrixDep_2]
  have hn : radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)).shiftByNegFirstMoment ≤ 1 := by
    rw [algebraMapInProof_147.2.1, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3]
    simpa using oneBound_65 A a.q (x.eval V.val)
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
      hK.powLePowOfLeOneInvPosLe (i := 3) (j := 40) (by norm_num), hK.mulBoundInProof_6 (i := 2) (j := 3) (by norm_num), hK.valuePos_4 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJImpl.le
  rw [hΨ]
  linarith
end Arithmetic.E.RuleSystemTransfer
