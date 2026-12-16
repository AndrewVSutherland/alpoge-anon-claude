module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.GaloisPrimeEstimates.ParameterInequalities.DistBound
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixBound_89 (w : PairMemDomUpperData L) {T matrixInProof_20 t : ℝ} (hT : 100 ≤ T) (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hAlgebraMapLeT : w.algebraMapInProof ≤ T)
    (ht1Impl : 1 ≤ t) (ht : t ≤ matrixInProof_20) {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (hZImpl : IsUniformLocal Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.RangeStepCondition y ∧ IsIntegerStepWithin y (matrixInProof_105 matrixInProof_20 T) ∧ w.heightImpl y ≤ matrixInProof_20 ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • entropyFiltration w.W Z) ≤ 3 ∧
      (∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P y) (t.toNNReal • entropyFiltration (w.A.res P) Z) ≤ 3) ∧
      radius y ^ 2 ≤ 10 * matrixInProof_20 ^ 2 * T := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hLoc : Loc Z := hZImpl.1
  have hHZ : ArithmeticProofFramework.ResidueGeometry.H Z ≤ 2 * T := by
    rw [IsUniformLocal.H hZImpl]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have hHImpl : ArithmeticProofFramework.ResidueGeometry.H Z ≤ T ^ 2 := by nlinarith
  have hLogBound_37 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0Impl).trans (by linarith)
  have hLogIdentity_19 : Real.log t ≤ matrixInProof_20 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have differentiableOnEqExp : Real.log (T * t) ≤ T + matrixInProof_20 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (matrixInProof_105 matrixInProof_20 T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ matrixInProof_20 * 20 * T * (1 + T + matrixInProof_20) := by
      have hAlgebraMapNeZero : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ matrixInProof_20 * 20 * T * (1 + Real.log (T * t)) := by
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
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := distBound_46 w hLoc coefficientNormInProof hHImpl ht1Impl hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.algebraMapInProof * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right hAlgebraMapLeT hX
    have e2 : T * (t * T + t + 1) ≤ matrixInProof_20 ^ 2 * T ^ 2 := by
      have b1Impl : t * T ≤ matrixInProof_20 * T := mul_le_mul_of_nonneg_right ht hT0Impl.le
      have b2Impl : matrixInProof_20 * T + matrixInProof_20 + 1 ≤ matrixInProof_20 ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have hAddBound_16 : radius (entropyFiltration w.W Z) ^ 2 = ArithmeticProofFramework.ResidueGeometry.H Z := radius_sq_entropyFiltration_eq_entropy hLoc
    have hFinitePlace : radius (entropyFiltration w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ radius (entropyFiltration w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : radius y ≤ 3 + t * (2 * √T) := by
      have h1 : radius y ≤ dist y (t.toNNReal • entropyFiltration w.W Z) + radius (t.toNNReal • entropyFiltration w.W Z) :=
        dist_triangle _ _ _
      rw [RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * radius (entropyFiltration w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left hFinitePlace (by linarith)
      linarith
    have hy0 : 0 ≤ radius y := dist_nonneg
    have hsTImpl : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ matrixInProof_20 * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + matrixInProof_20 * (2 * √T)) ^ 2 ≤ 10 * matrixInProof_20 ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - matrixInProof_20 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory
