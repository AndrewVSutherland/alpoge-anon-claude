module

public import P.GaussianGeometryEstimates.Ultralimits.DistLePow
public import P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {a c : ℕ}

private theorem lowPowBoundLe (hM : M.mass = 1) {z : M.F} {ρ : ℕ} (h : BinaryForms.IsIntegerStepWithin z ρ) : RadialMetricAction.radius z ≤ ρ := by
  obtain ⟨-, low, high⟩ := supportMonomialIff.2 h
  have sq := L2Filtration.powBoundInProof_60 low high
  rw [show ArithmeticProofFramework.totalRank (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (valueNonneg z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

def castAddEqV (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) (ρ v)) :
    BinaryForms.Data M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  pairwise_point_ne v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

theorem finCasesGt_3 (z : Fin 4 → M.F) (ρ h) : (fun v => (castAddEqV ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem finCasesSupportMonomial (z : Fin 4 → M.F) (ρ h) : (castAddEqV ha hac z ρ h).subalgebraMvPolynomial (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [BinaryForms.Data.natDegreeNeEval, castAddEqV, this.ne']

theorem onePointBound (hM : M.mass = 1) {z₀ z₁ existsEqNegOfNatSmul y : M.F} (ρ) (h : ∀ v, BinaryForms.IsIntegerStepWithin (![z₀, z₁, existsEqNegOfNatSmul, y] v) (ρ v)) :
    RadialMetricAction.radius ((castAddEqV ha hac _ ρ h).ringHomBound (1, -1)) ≤
      RadialMetricAction.radius (supportMonomialData_3 hM (onePoint_2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RadialMetricAction.radius y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have rangeInt : ∀ v : Fin 3, BinaryForms.IsIntegerStepWithin (![z₀, z₁, existsEqNegOfNatSmul] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have revInProof_3 : ∀ v, BinaryForms.IsIntegerStepWithin (![z₀, z₁, existsEqNegOfNatSmul, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, BinaryForms.IsIntegerStepWithin.aevalIff.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := equivFinIdentity (injectiveOnePoint (K := ℚ)) rangeInt
  have drop : (castAddEqV ha hac _ ρ revInProof_3).saturatedFiltration.fiber (1, -1) = D.saturatedFiltration.fiber (1, -1) := by
    have e := BinaryForms.natAbsIdentity_4 D (castAddEqV ha hac _ ρ revInProof_3) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [castAddEqV, onePoint_2, BinaryForms.toZeroMatrix]
    · rw [hz]
      fin_cases v <;> simp [castAddEqV]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : RadialMetricAction.radius (D.saturatedFiltration.fiber (1, -1)) = RadialMetricAction.radius (supportMonomialData_3 hM (onePoint_2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) := by
    have e : supportMonomialData_3 hM (onePoint_2 ℚ) D.z (1, -1) = D.saturatedFiltration.fiber (1, -1) := supportMonomialDataEq hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact dataIdentityHsEq hM injectiveOnePoint (fun v => ⟨_, rangeInt v⟩) p0 (by simp)
  have evalBoundInProof := BinaryForms.distBound_11 (castAddEqV ha hac _ ρ h) (castAddEqV ha hac _ ρ revInProof_3) rfl (1, -1) p0
  rw [drop, BinaryForms.Data.stepIdentityUnusedVariablesEq _ (finCasesSupportMonomial ha hac _ ρ h)] at evalBoundInProof
  have sum : ∑ v, dist (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![z₀, z₁, existsEqNegOfNatSmul, 0] v) = RadialMetricAction.radius y := by
    simp [Fin.sum_univ_four, RadialMetricAction.radius]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left evalBoundInProof _)

theorem supportMonomial_32 (z : Fin 4 → M.F) (ρ h) :
    BinaryForms.IsIntegerStepWithin ((castAddEqV ha hac z ρ h).ringHomBound (1, -1)) (∑ v, ρ v) :=
  BinaryForms.Data.stepIdentityUnusedVariablesEq _ (finCasesSupportMonomial ha hac z ρ h) ▸ (castAddEqV ha hac z ρ h).onePointInfty (by simp)

theorem supportMonomialLeSupp {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} (hubImpl : d.SupportMonomialDataCondition C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ existsEqNegOfNatSmul y : A.M.F} {ρ₀ ρ₁ : ℕ} (hOneBound_25 : 1 ≤ ρ₀) (hSizeLePow : 1 ≤ ρ₁)
    (fin : ∀ v, A.IsFiniteStepGenerated (![z₀, z₁, existsEqNegOfNatSmul, y] v)) (int : ∀ v, BinaryForms.IsIntegerStepWithin (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) : ∃ h' : A.M.F, A.IsFiniteStepGenerated h' ∧ BinaryForms.IsIntegerStepWithin h' (3 * ρ₀ + ρ₁) ∧
      RadialMetricAction.radius h'.shiftByNegFirstMoment ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.suppLog ν y + A.mvPolynomialInProof_4 a y z₀ + A.mvPolynomialInProof_4 b y z₁ + A.mvPolynomialInProof_4 c y existsEqNegOfNatSmul + d.logBound_16 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (RadialMetricAction.radius y.shiftByNegFirstMoment * (RadialMetricAction.radius (supportMonomialData_3 A.mass (onePoint_2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RadialMetricAction.radius y) +
          9 * ρ₁ ^ 2) + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - d.suppLog ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, isRelPrimeBind⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have lab := range ▸ supportMonomial_32 ha hac _ _ int
  have isMaximalIffAlgebraMap := L2Filtration.rBound_2 (L := A.M.Sub Unit) A.mass ((castAddEqV ha hac _ _ int).ringHomBound (1, -1))
  refine ⟨_, ArithmeticGaussianGeometry.imageSubset _ fin _, lab, isMaximalIffAlgebraMap.trans (lowPowBoundLe A.mass lab), fun hν => ?_⟩
  have ub := hubImpl a b c (castAddEqV ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc isRelPrimeBind hOneBound_25 hSizeLePow fin rfl (finCasesGt_3 ha hac _ _ int) hν
  rw [show (castAddEqV ha hac _ _ int).sumR = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (isMaximalIffAlgebraMap.trans (onePointBound ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (valueNonneg y.shiftByNegFirstMoment))
  refine ub.trans ?_
  change _ * RadialMetricAction.radius y.shiftByNegFirstMoment * _ + _ + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - _ + _ ≤ _
  linarith

end ArithmeticProofFramework.Ultralimits
