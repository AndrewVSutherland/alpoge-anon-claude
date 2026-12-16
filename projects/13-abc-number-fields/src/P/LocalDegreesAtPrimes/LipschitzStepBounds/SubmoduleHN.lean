import P.LocalDegreesAtPrimes.LipschitzStepBounds.PostCarrier
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.StepBound

open scoped NNReal
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

theorem negAddRevEq {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

theorem mulLePow_26 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem submoduleHN_3 : idealMvPowerSeries_3 := by
  intro A d q w Θ R N m submoduleInProof_37 hMvPolynomialIdentity_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).integralIdentity ((A.pl q).isUnitIffEval (m • w)) = 0 := ((A.pl q).integralIdentityIdentity (m • w) (m • w)).2.1
  have toSubmoduleInProof_3 : StepLogCondition ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := supportMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLogCondition Θ 1 ((N * R : ℕ) : ℝ) :=
    (supportMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.scalarColumnImageBound_3 one_pos (submoduleInProof_37.smul _) hMvPolynomialIdentity_24 toSubmoduleInProof_3 mΘ q _ hvol
  have h1 := ((A.pl q).matrixEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_9, matrixEqPow] at h1
  have h2 := (abs_le.1 ((A.pl q).distBound_13 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).isUnitIffEval (m • w)))).2
  rw [(A.pl q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3] at h2
  have h3 := (A.pl q).natAbsEqMul m 0 Θ ((A.pl q).isUnitIffEval (m • w))
  rw [L2Filtration.natAbsEqX] at h3
  have hsq := powEqMatrix ((N : ℝ≥0) • w.shiftByNegFirstMoment) Θ.shiftByNegFirstMoment
  rw [← L2Filtration.eqOrNeFieldSimpEq, negAddRevEq, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, matrixIdentity_4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixIdentity_28 := mulLePow_26 (W := radius w.shiftByNegFirstMoment) (B := radius ((N : ℝ≥0) • w ⊞₂ Θ).shiftByNegFirstMoment)
      (I := conePairing w.shiftByNegFirstMoment Θ.shiftByNegFirstMoment)
    (T := radius Θ.shiftByNegFirstMoment) hN' hsq
  unfold contDiffAtEqFderiv
  rw [h3, L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).isUnitIffEval (m • w)) ≤ A.scalarColumnImage q ((N : ℝ≥0) • w) Θ
      + m * radius w.shiftByNegFirstMoment * radius ((N : ℝ≥0) • w ⊞₂ Θ).shiftByNegFirstMoment - N * m * radius w.shiftByNegFirstMoment ^ 2 := by
    nlinarith
  have hm2Impl := mul_le_mul_of_nonneg_left hMatrixIdentity_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N)) = m * m * (radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end Arithmetic.E.ValuationSubringMvPolynomial
