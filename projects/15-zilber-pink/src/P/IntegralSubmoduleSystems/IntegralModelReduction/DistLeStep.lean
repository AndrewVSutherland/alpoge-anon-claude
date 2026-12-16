module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ToFLeAlgebraMap
public import P.IntegralSubmoduleSystems.IntegralModelReduction.MulBound
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

theorem distLeStep {k : ℕ} (D : Data M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : O}
    (hst : s ≠ t) (hP : s - t ∈ 𝔓) (ht : D.subalgebraMvPolynomial (algebraMap O 𝔽 t, 1)) :
    dist (B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 t, 1)).shiftByNegFirstMoment))
        (B.surjectiveIffValuation.isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber (algebraMap O 𝔽 s, 1)).shiftByNegFirstMoment)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, B.relGrpOver_3 (D.saturatedFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : M.mass = 1 := B.matrixIdentity_7
  have hm' : totalRank (M.Sub Unit) = 1 := B.surjectiveIffValuation.totalRank_eq_one
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hValueNeZero_17 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hi0Impl : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero hValueNeZero_17
  have ht' : (algebraMap O 𝔽 t, (1 : 𝔽)) ≠ 0 := by simp
  have hs' : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp
  have hz : IsIntegerStepWithin (roundedTruncation (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.saturatedFiltration.fiber (algebraMap O 𝔽 t, 1))) (R₀ + 1) :=
    rangeStepIdentity (R₀ + 1) _
  have htc := B.toFLeAlgebraMap D.saturatedFiltration hst hP hz
  rw [D.sumIdentity_3 hs'] at htc
  have hdetImpl : (toF (matrixInProof_31 t) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [toF, matrixInProof_31, Matrix.det_fin_two]
  have pairInProof_27 : (-(toF (matrixInProof_31 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1, (toF (matrixInProof_31 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) =
      (algebraMap O 𝔽 t, (1 : 𝔽)) := by
    simp [toF, matrixInProof_31]
  have hoff : D.subalgebraMvPolynomial (-(toF (matrixInProof_31 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1,
      (toF (matrixInProof_31 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) := by rw [pairInProof_27]; exact ht
  have hct := BinaryForms.addBound_2 hm D hk (toF (matrixInProof_31 t)) hdetImpl hoff (k : ℝ≥0) (by simp) hValueNeZero_17 _ (R₀ + 1) hz
  dsimp only at hct
  rw [pairInProof_27, ← D.stepIdentityUnusedVariablesEq ht] at hct
  have hrtImpl := rBoundLe hm D ht'
  have hValuationIff := sqrtSqValueNonnegEq hm D hs' ht'
  have hlab := D.onePointInfty ht'
  generalize D.saturatedFiltration.fiber (algebraMap O 𝔽 t, 1) = matrixInProof_38 at hz htc hct hrtImpl hValuationIff hlab ⊢
  generalize D.saturatedFiltration.fiber (algebraMap O 𝔽 s, 1) = HsImpl at htc hValuationIff ⊢
  generalize ratFunc_83 : roundedTruncation (R₀ + 1) ((k : ℝ≥0)⁻¹ • matrixInProof_38) = z at hz htc hct
  generalize hIdef : (∫ a, B.relGrpOver_3 (D.saturatedFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := B.surjectiveIffValuation with hvImpl
  have hMatrixEqLtOfLeOfLt : ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, L2Filtration.valueEqZero_13 hm', mul_zero]
  have hAevalNeMapMul : ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, L2Filtration.valueEqZero_13 hm', mul_zero]
  have hδ : dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) ≤ 1 := by
    rw [← stepBoundMulIdentityEq hi0Impl matrixInProof_38, ← ratFunc_83]
    exact (L2Filtration.distBound_2 hm' _ _).trans (distLeOne hm (by omega) hlab (mulBoundInProof_11 D hR))
  have hValueNonneg : 0 ≤ dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) := dist_nonneg
  have hr : radius ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) * k = radius matrixInProof_38.shiftByNegFirstMoment := by
    rw [valuationIdentity_3]; push_cast; field_simp
  have hrs : radius ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment) = radius ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) := by
    rw [valuationIdentity_3, valuationIdentity_3, hValuationIff]
  have hr0 : 0 ≤ radius ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) := valueNonneg _
  have hrR : radius ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) ≤ R₀ := by
    have h2 : (D.sumR : ℝ) ≤ k * R₀ := by exact_mod_cast mulBoundInProof_11 D hR
    nlinarith
  generalize maxInProof_116 : radius ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) = r at hr hrs hr0 hrR
  have key1Impl : (k : ℝ) * r ^ 2 - dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) * ((k : ℝ) * r) - I ≤ v.b HsImpl (v.isUnitIffEval z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    nlinarith [hct, htc, e]
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment) n = (k : ℝ)⁻¹ * v.b HsImpl n := by
    intro n
    rw [← stepBoundMulIdentityEq hi0Impl HsImpl]
    show v.b (((k : ℝ≥0)⁻¹ • HsImpl).shift (-((k : ℝ≥0)⁻¹ • HsImpl).firstMoment)) n = _
    rw [v.natAbsEqMul]
    push_cast
    rfl
  have key2Impl : r ^ 2 - dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment) (v.isUnitIffEval z) := by
    rw [hb]
    have : r ^ 2 - dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left key1Impl (inv_nonneg.2 hkInProof.le)
  have hValuationEqOne_3 : v.integralIdentity (v.isUnitIffEval z) = 0 := (v.integralIdentityIdentity z z).2.1
  have hvt : v.integralIdentity (v.isUnitIffEval ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment)) = 0 := (v.integralIdentityIdentity ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) 0).2.1
  have hν : dist (v.isUnitIffEval z) (v.isUnitIffEval ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment)) ≤ dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) := by
    have := (v.integralIdentityIdentity z ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment)).1
    rwa [xIdentity_3 hMatrixEqLtOfLeOfLt] at this
  have hDistGtToNNReal_2 : v.b ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment) (v.isUnitIffEval z) - v.b ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment) (v.isUnitIffEval ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment)) ≤
      r * dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) := by
    have h := subLeDist_4 v hAevalNeMapMul hValuationEqOne_3 hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment) (v.isUnitIffEval z) - v.b ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment) (v.isUnitIffEval ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment))| :=
          le_abs_self _
      _ ≤ r * dist (v.isUnitIffEval z) (v.isUnitIffEval ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment)) := h
      _ ≤ r * dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) := mul_le_mul_of_nonneg_left hν hr0
  have hEqOnSubscheme := (v.matrixEqDist ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment) ((k : ℝ≥0)⁻¹ • HsImpl.shiftByNegFirstMoment)).2 _ hvt
  rw [v.distIdentity_5, xIdentity_3 hMatrixEqLtOfLeOfLt, xIdentity_3 hAevalNeMapMul, hrs, maxInProof_116] at hEqOnSubscheme
  have hδr : dist z.shiftByNegFirstMoment ((k : ℝ≥0)⁻¹ • matrixInProof_38.shiftByNegFirstMoment) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [key2Impl, hDistGtToNNReal_2, hEqOnSubscheme, hδr]

end PairCondition
end ZeroFreeHalfPlane.Field
