import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem negAddRevEq_4 {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) :
    u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

private theorem addBound_382 {A : SubmoduleMaskElimMaskData} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    radius (y ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ radius y.shiftByNegFirstMoment + k := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ : radius (L2Filtration.ofLatticeElement T) ≤ 1 := by
    have h₂ := (L2Filtration.leTopOrdNonnegLe T).trans_eq hm
    rw [← L2Filtration.powIdentity_5] at h₂
    nlinarith [valueNonneg (L2Filtration.ofLatticeElement T)]
  have h₃ := (L2Filtration.rBound_2 hm (L2Filtration.ofLatticeElement T)).trans h₁
  rw [← negAddRevEq_4, L2Filtration.eqOrNeFieldSimpEq]
  have h₄ : radius (y.shiftByNegFirstMoment ⊞₂ (k : ℝ≥0) • (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment) ≤
      radius y.shiftByNegFirstMoment + radius ((k : ℝ≥0) • (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment) := by
    simpa [RadialMetricAction.radius] using RadialMetricAction.distBound y.shiftByNegFirstMoment ((k : ℝ≥0) • (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment) 0 0
  rw [valuationIdentity_3, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem lamLeMul {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) (k casesZero ny : ℝ)
    (hk₁ : K.erImpl 4 ≤ k) (hk₂ : k ≤ 2 * K.erImpl 4) (hnx : casesZero ≤ K.Q * K.lam) (hny : ny ≤ casesZero + k) :
    K.erImpl 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.erImpl 60 + k / (K.Q : ℝ) ^ 15 + K.S.algebraicIndependentEqZero) + K.erImpl 40 +
      2 * K.erImpl 9 * K.lam + k ^ 2 / 2 + K.erImpl 10 * (2 * casesZero + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.erImpl 3 := by
  have hlam := hK.lamStrictBound
  have hk0Impl : 0 ≤ k := (hK.valuePos_4 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.erImpl 60 = K.erImpl 49 := hK.powIdentity_4 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.erImpl 19 = K.erImpl 8 := hK.powIdentity_4 rfl
  have e3Impl : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.erImpl 19 := by
    rw [div_le_iff₀ (hK.powStrictBound_2 15)]
    have : (K.Q : ℝ) ^ 15 * K.erImpl 19 = K.erImpl 4 := hK.powIdentity_4 rfl
    linarith
  have e4 : K.lam * K.S.algebraicIndependentEqZero ≤ K.erImpl 60 :=
    calc K.lam * K.S.algebraicIndependentEqZero ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 hlam.le
      _ = K.erImpl 60 := by rw [RealDepData.LamLowDepData.lamIdentity_4]; ring
  have f1 := mul_le_mul_of_nonneg_left e3Impl (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left e4 (hK.powStrictBound_2 11).le
  have f3Impl : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.erImpl 19) = 2 * K.lam * K.erImpl 8 := by rw [← e2]; ring
  have f4 : (K.Q : ℝ) ^ 11 * K.lam * (K.erImpl 60 + k / (K.Q : ℝ) ^ 15 + K.S.algebraicIndependentEqZero) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.erImpl 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.algebraicIndependentEqZero) := by ring
  have subNeZero := (hK.valuePos_4 10).le
  have a1 := mul_le_mul_of_nonneg_left hny subNeZero
  have a2 := mul_le_mul_of_nonneg_left hnx subNeZero
  have hMulEqZeroIdentity : (K.Q : ℝ) * K.erImpl 10 = K.erImpl 9 := hK.addIdentity_58 9
  have a3 : K.erImpl 10 * (K.Q * K.lam) = K.erImpl 9 * K.lam := by rw [← hMulEqZeroIdentity]; ring
  have a4Impl := mul_le_mul_of_nonneg_left hk₂ hk0Impl
  have b1Impl : 1 / (K.Q : ℝ) ^ 60 ≤ K.erImpl 60 := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]; gcongr; exact hK.lamBound_3
  have c1 := mul_le_mul_of_nonneg_left (hK.mulBoundInProof_6 (show 3 < 4 by norm_num)) hk0Impl
  have c2 := mul_le_mul_of_nonneg_left (hK.mulBoundInProof_6 (show 3 < 10 by norm_num)) hk0Impl
  have c3Impl := mul_le_mul_of_nonneg_left (hK.mulBoundInProof_6 (show 8 < 9 by norm_num)) hlam.le
  have ofNatCond := mul_le_mul_of_nonneg_left (hK.mulBoundInProof_6 (show 7 < 8 by norm_num)) hlam.le
  have ofNatCond_2 := mul_le_mul_of_nonneg_left (hK.mulBoundInProof_6 (show 7 < 49 by norm_num)) hlam.le
  have dvdRflAlg := hK.mulBoundInProof_6 (show 7 < 40 by norm_num)
  have dvdRflMk := hK.mulBoundInProof_6 (show 7 < 49 by norm_num)
  have htFinrankBound := hK.mulBoundInProof_6 (show 7 < 60 by norm_num)
  have mkHu : K.erImpl 7 ≤ K.lam * K.erImpl 7 := le_mul_of_one_le_left (hK.valuePos_4 7).le hK.lamBound_3
  have p1 : K.erImpl 4 * K.erImpl 3 = K.erImpl 7 * K.lam := RealDepData.LamLowDepData.mulEqLam 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.valuePos_4 3).le
  have valuePosOneNeZero : 0 ≤ K.lam * K.erImpl 7 := mul_nonneg hlam.le (hK.valuePos_4 7).le
  rw [f4, e1]
  linarith

theorem depMatrix_3 : DepConditionCondition_23 := by
  intro hCardEqCardLeUniv hMk aevalCoeff_5 hBallMembership_2 hPolynomialIdentity_2 A n ι _ _ K dep τ a hK hS V ω p x hω hp rulesInProof_11 hx heightLeFinrank
  have hM := hMk K hK
  have hR := aevalCoeff_5 K hK a.F (K.mvPolynomialIffEval (matrixInProof_2 dep))
  have hSLImpl := hCardEqCardLeUniv K.S a.F
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β))
  generalize V.x 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPointSubmoduleBound, hNatDegreeIdentity_2, hLam_21⟩ := hBallMembership_2 a hK hS V x hx heightLeFinrank
  generalize x.eval V.val = T at hPointSubmoduleBound hNatDegreeIdentity_2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrtInProof_22⟩ := hK.mulBoundInProof_13
  generalize ⌈K.erImpl 4⌉₊ = k at hk₁ hk₂ hk₀ sqrtInProof_22
  have hAevalNeZero_4 : 1 ≤ K.Q ^ 10 := hK.oneLePow 10
  have hSubmoduleConditionIdentity : K.SubmoduleCondition_8 1 y := hrp.1
  have hlowImpl : K.S.SubmoduleCondition y := hM.submoduleCondition_6 _ (hM.mid 1 y hSubmoduleConditionIdentity hAevalNeZero_4)
  have hind := hM.ind k T y hPointSubmoduleBound hNatDegreeIdentity_2 sqrtInProof_22 hSubmoduleConditionIdentity
  have hLevelEqLow : K.S.SubmoduleCondition ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) := hM.submoduleCondition_6 _ hind.1
  have hrpImpl : K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) y (K.erImpl 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.powLePowOfLeOneInvPosLe (by norm_num : 50 ≤ 60)) (by norm_num) hAevalNeZero_4
  obtain ⟨hdist, hb⟩ := rulesInProof_11 y hrpImpl
  have hπ : 0 ≤ K.π := hK.arithmeticOrder.1.le
  have hμ := hK.valueNonneg_10
  have hLevelIdentity_2 := hSLImpl.mono y _ _ _ (K.erImpl 60) (10 * K.π) K.μ (hR.levelInProof _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevelIdentity_3 := hSLImpl.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hLam_21 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.powLeF (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.oneLeLam 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.oneLeLam 20) hK.lamBinEntropy_2.1
    linarith [hK.lamBinEntropy_2.2.1]
  have hsh := hSLImpl.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (hSLImpl.box y _ _ _ _ _ _ hLevelIdentity_2 hLevelIdentity_3 hlowImpl hLevelEqLow) le_rfl le_rfl hm
  have he0 : 0 ≤ K.erImpl 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.algebraicIndependentEqZero :=
    add_nonneg (add_nonneg (hK.valuePos_4 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 hsh
  have hValueEqZero_15 : k ≤ K.S.ratFuncSubmodule :=
    sqrtInProof_22.trans ((Nat.le_mul_of_pos_left _ (hK.oneLePow 200)).trans hK.low.1)
  have hubImpl := hPolynomialIdentity_2 K.S.c₀ K.J (K.erImpl 10) _ _ a.q a.Λ p y T K.S.ratFuncSubmodule k K.S.bGt.twist K.S.one_le hValueEqZero_15 hfin
    hlowImpl.2.1 hPointSubmoduleBound a.integralIdentity hp hK.valuePos_3.le (hK.valuePos_4 10).le hdist (hb y) htop hDx
  have hC : K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.ratFuncSubmodule := by exact_mod_cast K.S.one_le
    have differentiableOnEqExp : Real.log (2 * K.S.ratFuncSubmodule) ≤ 2 * K.S.ratFuncSubmodule :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.S.c₀ * K.S.ratFuncSubmodule * (2 * K.S.ratFuncSubmodule) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg K.S.bGt.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.lamBinEntropy
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul hK k _ _ hk₁ hk₂ hnx
    (addBound_382 y T k)) hK.valuePos_3.le
  have hkInProof : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ hkInProof
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
