module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.BinaryFormInterpolation.NodeTaylorMatrices.ElimEqMatrix
public import P.BinaryFormInterpolation.NodeTaylorMatrices.InjectiveNode
public import P.BinaryFormInterpolation.NodeTaylorMatrices.DegBound
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

theorem logBound_568 {H : ℕ} (hH : 1 ≤ H) :
    Real.log (4 * H) ≤ 2 * Real.log (2 * H) := by
  have hHImpl : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [← Real.log_rpow (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith

theorem logBound_111 {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    Real.log (((4 * H) ^ n : ℕ) : ℝ) ≤ n * (2 * Real.log (2 * H)) := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (logBound_568 hH) (Nat.cast_nonneg n)

theorem univLeDist : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (U hGt_10 : Fin k → Fin (2 * b) → A.M.Sub Unit),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b →
    (∀ v, Monotone (U v)) → (∀ v, Monotone (hGt_10 v)) → (∀ v m, hGt_10 v m ≤ U v m) →
    (∀ v m, A.IsStepGenerated (U v m)) → (∀ v m, A.IsStepGenerated (hGt_10 v m)) →
      |matrixPowerSeries node d b (subInProof_96 U) - matrixPowerSeries node d b (subInProof_96 hGt_10)| ≤
        (FiniteMassSubmoduleSystem.rank (subInProof_96 U) - FiniteMassSubmoduleSystem.rank (subInProof_96 hGt_10)) * (C * k * b * Real.log (2 * H)) +
          C * lamBinEntropy (6 * k * b) := by
  refine ⟨40, ?_⟩
  intro A d k node H b U hGt_10 hinj hH hn _hb hU hU'' hle hW hScInProof_3
  classical
  have hMulEqBy_8 : A.IsStepGenerated (subInProof_96 U) := ArithmeticGaussianGeometry.submoduleSystemSub_3 fun v => ArithmeticGaussianGeometry.submoduleSystem fun m => hW v m
  have hSubmoduleSystemIdentity_9 : A.IsStepGenerated (subInProof_96 hGt_10) := ArithmeticGaussianGeometry.submoduleSystemSub_3 fun v => ArithmeticGaussianGeometry.submoduleSystem fun m => hScInProof_3 v m
  have hVleImpl : subInProof_96 hGt_10 ≤ subInProof_96 U := SubmoduleSystem.Sub.subBound_5 fun v => BinaryForms.subTopUniqueLe fun m => hle v m
  obtain ⟨hIntermediateFieldIdentity, dvdRefl⟩ := matrixEqPull node hinj b hU
  obtain ⟨hNodeHU_2, hNodeHU⟩ := matrixEqPull node hinj b hU''
  have hGammaIdentity_2 : A.IsStepGenerated (pull node b (subInProof_96 U)) := ArithmeticGaussianGeometry.comapSubmoduleSub _ hMulEqBy_8
  have hPullIdentity_9 : A.IsStepGenerated (pull node b (subInProof_96 hGt_10)) := ArithmeticGaussianGeometry.comapSubmoduleSub _ hSubmoduleSystemIdentity_9
  have hPullEqSubmoduleSystem : pull node b (subInProof_96 hGt_10) ≤ pull node b (subInProof_96 U) := SubmoduleSystem.Sub.monotoneSetoid _ hVleImpl
  have wittVector_115 : StepLogCondition_2 (intMatrixCast ℚ (PbImpl node b)) (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := nodeInProof_6 node hH hn b x y
    simp only [intMatrixCast, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have cardInProof_125 : StepLogCondition_2 (intMatrixCast ℚ (matrixInProof_55 node b)) (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := matrixNode node hH hn b x y
    simp only [intMatrixCast, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have hPowEqOneLePow_84 : 1 ≤ (4 * H) ^ (20 * k * b) := Nat.one_le_pow _ _ (by omega)
  have hPowEqOneLePow_59 : 1 ≤ (4 * H) ^ (6 * k * b) := Nat.one_le_pow _ _ (by omega)
  have relGt_5 := ZeroFreeHalfPlane.degBoundInProof_6 d hMulEqBy_8 hSubmoduleSystemIdentity_9 hVleImpl (PbImpl node b) (injectiveNode node hinj b) hPowEqOneLePow_84 wittVector_115
  have hMatrixIdentity_133 := ZeroFreeHalfPlane.degBoundInProof_6 d hGammaIdentity_2 hPullIdentity_9 hPullEqSubmoduleSystem (matrixInProof_55 node b) (injectiveMatrix_19 node hinj b) hPowEqOneLePow_59 cardInProof_125
  have hEvalDistinctEqPull : ArithmeticGaussianGeometry.rationalImage (PbImpl node b) (subInProof_96 U) = pull node b (subInProof_96 U) := hIntermediateFieldIdentity
  have hEvalDistinctEqPull_2 : ArithmeticGaussianGeometry.rationalImage (PbImpl node b) (subInProof_96 hGt_10) = pull node b (subInProof_96 hGt_10) := hNodeHU_2
  have hOneMulVecIdentity : ArithmeticGaussianGeometry.rationalImage (matrixInProof_55 node b) (pull node b (subInProof_96 U)) = subInProof_96 U := dvdRefl
  have hEvalDistinctIdentity_5 : ArithmeticGaussianGeometry.rationalImage (matrixInProof_55 node b) (pull node b (subInProof_96 hGt_10)) = subInProof_96 hGt_10 := hNodeHU
  rw [hEvalDistinctEqPull, hEvalDistinctEqPull_2] at relGt_5
  rw [hOneMulVecIdentity, hEvalDistinctIdentity_5] at hMatrixIdentity_133
  have hPullIdentity_7 : FiniteMassSubmoduleSystem.rank (pull node b (subInProof_96 U)) = FiniteMassSubmoduleSystem.rank (subInProof_96 U) := by
    rw [← WordSumSumSumCommTheory.evalDistinctIdentity_2 (injectiveMatrix_19 node hinj b), hOneMulVecIdentity]
  have hPullIdentity_15 : FiniteMassSubmoduleSystem.rank (pull node b (subInProof_96 hGt_10)) = FiniteMassSubmoduleSystem.rank (subInProof_96 hGt_10) := by
    rw [← WordSumSumSumCommTheory.evalDistinctIdentity_2 (injectiveMatrix_19 node hinj b), hEvalDistinctIdentity_5]
  rw [hPullIdentity_7, hPullIdentity_15] at hMatrixIdentity_133
  have hcard : Fintype.card (Fin (2 * b) × Fin k) + 2 * Fintype.card (Fin (2 * b) × Fin k) = 6 * k * b := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at relGt_5 hMatrixIdentity_133
  have hD : 0 ≤ FiniteMassSubmoduleSystem.rank (subInProof_96 U) - FiniteMassSubmoduleSystem.rank (subInProof_96 hGt_10) := sub_nonneg.2 (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe hVleImpl)
  have hM : 0 ≤ lamBinEntropy (6 * k * b) := valueNonneg_22 _
  have hL : 0 ≤ Real.log (2 * H) := by
    have : (1 : ℝ) ≤ 2 * H := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    exact Real.log_nonneg this
  have memOfValuationLeOne := logBound_111 hH (20 * k * b)
  have locInProof_64 := logBound_111 hH (6 * k * b)
  have hkbImpl : (0 : ℝ) ≤ (k : ℝ) * b := by positivity
  have matrixInProof_86 : (FiniteMassSubmoduleSystem.rank (subInProof_96 U) - FiniteMassSubmoduleSystem.rank (subInProof_96 hGt_10)) * Real.log (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) ≤
      (FiniteMassSubmoduleSystem.rank (subInProof_96 U) - FiniteMassSubmoduleSystem.rank (subInProof_96 hGt_10)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (memOfValuationLeOne.trans_eq ?_) hD
    push_cast
    ring
  have traceEnd : (FiniteMassSubmoduleSystem.rank (subInProof_96 U) - FiniteMassSubmoduleSystem.rank (subInProof_96 hGt_10)) * Real.log (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) ≤
      (FiniteMassSubmoduleSystem.rank (subInProof_96 U) - FiniteMassSubmoduleSystem.rank (subInProof_96 hGt_10)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (locInProof_64.trans ?_) hD
    push_cast
    nlinarith [mul_nonneg hkbImpl hL]
  unfold matrixPowerSeries
  rw [abs_le]
  constructor <;> nlinarith

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
