import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.Submonoid
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

namespace PlaceMatrixCondition
theorem addIdentityNegAddRevEq {L : Type*} [CompleteRankLattice L] (u w : L2Filtration L) : (u ⊞₂ w).shiftByNegFirstMoment = u.shiftByNegFirstMoment ⊞₂ w.shiftByNegFirstMoment := by
  symm
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

theorem powBoundInProof_539 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)
theorem distBound_248 {x x' : L2Filtration 𝔏} {c : ℝ} (h : v.b x' (v.isUnitIffEval x) - conePairing x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ≤ c)
    (h' : v.b x (v.isUnitIffEval x') - conePairing x'.shiftByNegFirstMoment x.shiftByNegFirstMoment ≤ c) :
    dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ^ 2 - 6 * c - 4 * (radius x.shiftByNegFirstMoment * √c) ≤ dist (v.isUnitIffEval x) (v.isUnitIffEval x') ^ 2 := by
  have short : ∀ y z, dist (v.isUnitIffEval y) (v.isUnitIffEval z) ≤ dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment := fun y z => (v.integralIdentityIdentity y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ (2 : ℝ≥0) • x'.shiftByNegFirstMoment := by rw [addIdentityNegAddRevEq, L2Filtration.eqOrNeFieldSimpEq]
  have hMatrixEqBy_27 : conePairing x.shiftByNegFirstMoment x'.shiftByNegFirstMoment + 2 * radius x'.shiftByNegFirstMoment ^ 2 ≤ conePairing x'.shiftByNegFirstMoment (x.shiftByNegFirstMoment ⊞₂ (2 : ℝ≥0) • x'.shiftByNegFirstMoment) := by
    have := matrixBound x'.shiftByNegFirstMoment x.shiftByNegFirstMoment ((2 : ℝ≥0) • x'.shiftByNegFirstMoment)
    rwa [matrixIdentity_2, matrixEqPow, matrixIdentity, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.isUnitIffEval (x ⊞₂ x')) (v.isUnitIffEval x) ≤ radius x'.shiftByNegFirstMoment := E.ValuationSubringMvPolynomial.distBound_93 v x x'
  have d₁₂ : dist (v.isUnitIffEval (x ⊞₂ x')) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')) ≤ radius x'.shiftByNegFirstMoment := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.shiftByNegFirstMoment = x'.shiftByNegFirstMoment ⊞₂ x'.shiftByNegFirstMoment := by
      simpa only [one_smul, one_add_one_eq_two] using (addIdentity_5 1 1 x'.shiftByNegFirstMoment).symm
    rw [two, addIdentityNegAddRevEq, e]
    simpa only [dist_self, zero_add, distIdentity_4] using distBound x.shiftByNegFirstMoment x'.shiftByNegFirstMoment x.shiftByNegFirstMoment (x'.shiftByNegFirstMoment ⊞₂ x'.shiftByNegFirstMoment)
  have hDistEqBy_21 : radius x'.shiftByNegFirstMoment ^ 2 - 2 * (c / 2) ≤ (dist (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine powBoundInProof_539 ?_
    have evalBoundInProof := (abs_le.1 (E.ValuationSubringMvPolynomial.subLeDist_10 v x' (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.matrixEqDist x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have isOpenMemTarget : dist (v.isUnitIffEval (x ⊞₂ x')) (mid (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((distBound_20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have signIdentity : radius x.shiftByNegFirstMoment ^ 2 - 2 * (c + radius x.shiftByNegFirstMoment * √c) ≤
      dist (v.isUnitIffEval x') (mid (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine powBoundInProof_539 ?_
    have evalBoundInProof := (abs_le.1 (E.ValuationSubringMvPolynomial.subLeDist_10 v x (v.isUnitIffEval x') (v.isUnitIffEval (x ⊞₂ x')))).1
    have low := (v.matrixEqDist x (x ⊞₂ x')).1
    have sup := matrixBound x.shiftByNegFirstMoment x.shiftByNegFirstMoment x'.shiftByNegFirstMoment
    have triImpl := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.isUnitIffEval x') (v.isUnitIffEval (x ⊞₂ x')) _).trans
      (add_le_add le_rfl isOpenMemTarget)) (valueNonneg x.shiftByNegFirstMoment)
    rw [addIdentityNegAddRevEq] at low
    rw [matrixEqPow] at sup
    rw [matrixIdentity] at h'
    linarith
  have side : dist (v.isUnitIffEval x') (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ radius x.shiftByNegFirstMoment ^ 2 + radius x'.shiftByNegFirstMoment ^ 2 + 2 * conePairing x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, integrableOnEqIoi, powEqMatrix, valuationIdentity_3, matrixIdentity_2, NNReal.coe_ofNat]
    linarith
  have cn := distBound_20 (v.isUnitIffEval x) (v.isUnitIffEval (x ⊞₂ (2 : ℝ≥0) • x')) (v.isUnitIffEval x')
  rw [integrableOnEqIoi, dist_comm]
  linarith
end PlaceMatrixCondition

theorem leTransSubNonneg : HeightTransferCondition_18 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.matrixEqDist x x').1) (matrixIdentity x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).shiftByNegFirstMoment = mid x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := by
    rw [L2Filtration.eqOrNeFieldSimpEq, PlaceMatrixCondition.addIdentityNegAddRevEq, midIdentity, one_div]
  have mulMemOfReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.isUnitIffEval x) ≤ 1 / 2 * dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := by
    refine (v.integralIdentityIdentity _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, distIdentity_13 _ _ mulMemOfReal]
  have d₂ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.isUnitIffEval x') ≤ (1 - 1 / 2) * dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := by
    refine (v.integralIdentityIdentity _ _).1.trans_eq ?_
    rw [mean, mid, distIdentity_16 _ _ mulMemOfReal]
  have isOpenMemTarget : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.isUnitIffEval x) (v.isUnitIffEval x')) ≤ √(2 * c + radius x.shiftByNegFirstMoment * √c) := by
    refine Real.le_sqrt_of_sq_le ((distBound_20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := PlaceMatrixCondition.distBound_248 v h h'
    linarith
  have matrixInProof_170 := v.distSubZero T (v.isUnitIffEval x) (v.isUnitIffEval x') _ mulMemOfReal
  have evalBoundInProof := (abs_le.1 (E.ValuationSubringMvPolynomial.subLeDist_10 v T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.isUnitIffEval x) (v.isUnitIffEval x')))).1
  have := mul_le_mul_of_nonneg_left isOpenMemTarget (valueNonneg T.shiftByNegFirstMoment)
  rw [mid] at evalBoundInProof this
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
