module

public import P.ResidueConePoints.ProjectiveLinePoints.Matrix
public import P.RationalPointApproximation.RationalPointSteps.DistBound2
public import P.RationalPointApproximation.BoxShearEstimates.ZModInr
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem matrixLeDist_6 (w : PairMemDomUpperData) {T matrixInProof_20 lo : ℝ} (hT : 100 ≤ T) (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hlo : 1 ≤ lo)
    (hLoLeMatrix_2 : lo ≤ matrixInProof_20) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (hH : H Z ≤ 4 * T) :
    ∃ x' : w.A.M.F, w.A.IsFiniteStepGenerated x' ∧ IsIntegerStepWithin x' (matrixInProof_105 matrixInProof_20 T) ∧ w.d.D x' ≤ 2000 * (lo * T + lo + 1) ∧
      dist x' (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry Z) ≤ 3 ∧
      (∀ P : Nat.Primes, dist (w.A.reduceFiltration P x') (lo.toNNReal • entropyFiltration (w.A.res P) Z) ≤ 3) ∧
      radius x' ^ 2 ≤ 10 * matrixInProof_20 ^ 2 * T := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hHImpl : H Z ≤ T ^ 2 := by nlinarith
  have hLogBound_37 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogEqBy_59 : Real.log lo ≤ matrixInProof_20 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have differentiableOnEqExp : Real.log (T * lo) ≤ T + matrixInProof_20 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : lo * 20 * T * (1 + Real.log (T * lo)) + 3 ≤ (matrixInProof_105 matrixInProof_20 T : ℝ) := by
    have h1 : lo * 20 * T * (1 + Real.log (T * lo)) ≤ matrixInProof_20 * 20 * T * (1 + T + matrixInProof_20) := by
      have hAlgebraMapNeZero : 0 ≤ 1 + Real.log (T * lo) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * lo); linarith
      calc lo * 20 * T * (1 + Real.log (T * lo)) ≤ matrixInProof_20 * 20 * T * (1 + Real.log (T * lo)) := by
            apply mul_le_mul_of_nonneg_right _ hAlgebraMapNeZero
            nlinarith
        _ ≤ matrixInProof_20 * 20 * T * (1 + T + matrixInProof_20) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : matrixInProof_20 * 20 * T * (1 + T + matrixInProof_20) + 3 ≤ matrixInProof_20 ^ 2 * T ^ 2 := by
      have a1 : 20 * matrixInProof_20 * T ^ 2 ≤ matrixInProof_20 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hMatrixBound_4 (by positivity : (0:ℝ) ≤ matrixInProof_20 * T ^ 2)
        nlinarith [this]
      have a2 : 20 * matrixInProof_20 ^ 2 * T ≤ matrixInProof_20 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ matrixInProof_20 ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * matrixInProof_20 * T + 3 ≤ matrixInProof_20 ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ matrixInProof_20 * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ matrixInProof_20 * T)
        nlinarith [this]
      nlinarith
    have h3 : matrixInProof_20 ^ 2 * T ^ 2 ≤ (matrixInProof_105 matrixInProof_20 T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, hP⟩ := distBound_46 w.bGt hZImpl coefficientNormInProof hHImpl hlo hR₀
  refine ⟨y, hf, hint, hD, hd, hP, ?_⟩
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry Z) ^ 2 = H Z := radius_sq_entropyFiltration_eq_entropy hZImpl
  have hFinitePlace : radius (entropyFiltration w.A.toGaussianGeometry Z) ≤ 2 * √T := by
    have h0 : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry Z) := dist_nonneg
    have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg T]
  have hny : radius y ≤ 3 + lo * (2 * √T) := by
    have h1 : radius y ≤ dist y (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry Z) + radius (lo.toNNReal • entropyFiltration w.A.toGaussianGeometry Z) :=
      dist_triangle _ _ _
    rw [RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ (by linarith)] at h1
    have : lo * radius (entropyFiltration w.A.toGaussianGeometry Z) ≤ lo * (2 * √T) := mul_le_mul_of_nonneg_left hFinitePlace (by linarith)
    linarith
  have hy0 : 0 ≤ radius y := dist_nonneg
  have hsTImpl : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hb : lo * (2 * √T) ≤ matrixInProof_20 * (2 * √T) := mul_le_mul_of_nonneg_right hLoLeMatrix_2 (by positivity)
  have hsq : (3 + matrixInProof_20 * (2 * √T)) ^ 2 ≤ 10 * matrixInProof_20 ^ 2 * T := by
    nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - matrixInProof_20 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
  nlinarith

end ZeroFreeHalfPlane
