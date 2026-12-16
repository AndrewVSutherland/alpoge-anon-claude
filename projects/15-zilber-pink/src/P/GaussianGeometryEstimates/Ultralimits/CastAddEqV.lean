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

private theorem lowPowBoundLe (hM : M.mass = 1) {z : M.F} {ρ : ℕ} (h : BinaryForms.IsIntegerStepWithin z ρ) : RadialMetricAction.radius z ≤ ρ :=
  have m := supportMonomialIff.2 h
  (sq_le_sq₀ (valueNonneg z) ρ.cast_nonneg).1 <|
    (L2Filtration.powBoundInProof_60 m.2.1 m.2.2).trans (mul_le_of_le_one_right (sq_nonneg _) hM.le)

theorem finCasesGt_3 (z : Fin 4 → M.F) (ρ h) : (fun v => (castAddEqV ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v i
  fin_cases v <;> fin_cases i <;> rfl

theorem finCasesSupportMonomial (z : Fin 4 → M.F) (ρ h) : (castAddEqV ha hac z ρ h).subalgebraMvPolynomial (1, -1) := by
  have hc : (0 : ℚ) < c + a := by positivity
  refine ⟨by simp, fun v => ?_⟩
  fin_cases v <;> (simp [BinaryForms.Data.natDegreeNeEval, castAddEqV]; try linarith)

theorem onePointBound (hM : M.mass = 1) {z₀ z₁ existsEqNegOfNatSmul y : M.F} (ρ) (h : ∀ v, BinaryForms.IsIntegerStepWithin (![z₀, z₁, existsEqNegOfNatSmul, y] v) (ρ v)) :
    RadialMetricAction.radius ((castAddEqV ha hac _ ρ h).ringHomBound (1, -1)) ≤
      RadialMetricAction.radius (supportMonomialData_3 hM (onePoint_2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RadialMetricAction.radius y := by
  have h0 : ∀ v, BinaryForms.IsIntegerStepWithin (![z₀, z₁, existsEqNegOfNatSmul, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, BinaryForms.IsIntegerStepWithin.aevalIff.mono (Nat.zero_le _)]
  set E := castAddEqV ha hac _ ρ h
  set E₀ := castAddEqV ha hac _ ρ h0
  have hp : ((1 : ℚ), (-1 : ℚ)) ≠ 0 := by simp
  have evalBoundInProof : dist (E.saturatedFiltration.fiber (1, -1)) (E₀.saturatedFiltration.fiber (1, -1)) ≤ RadialMetricAction.radius y := by
    refine (BinaryForms.distBound_11 E E₀ rfl (1, -1) hp).trans_eq ?_
    simp [Fin.sum_univ_four, E, E₀, castAddEqV, RadialMetricAction.radius]
  obtain ⟨D, hg, hz, -⟩ := equivFinIdentity (injectiveOnePoint (K := ℚ)) (z := ![z₀, z₁, existsEqNegOfNatSmul])
    (ρ := fun v => ρ (Fin.castSucc v)) fun v => by
      fin_cases v
      exacts [h 0, h 1, h 2]
  have drop : E₀.saturatedFiltration.fiber (1, -1) = D.saturatedFiltration.fiber (1, -1) := by
    have := BinaryForms.natAbsIdentity_4 D E₀ Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa [L2Filtration.natAbsEqX] using this
    · rw [hg]
      fin_cases v
      exacts [⟨1, by ext i; fin_cases i <;> simp [E₀, castAddEqV, BinaryForms.toZeroMatrix, onePoint_2]⟩,
        ⟨-1, by ext i; fin_cases i <;> simp [E₀, castAddEqV, BinaryForms.toZeroMatrix, onePoint_2]⟩,
        ⟨1, by ext i; fin_cases i <;> simp [E₀, castAddEqV, BinaryForms.toZeroMatrix, onePoint_2]⟩]
    · rw [hz]
      fin_cases v <;> simp [E₀, castAddEqV, L2Filtration.natAbsEqX]
    · fin_cases w
      exacts [(hw ⟨0, rfl⟩).elim, (hw ⟨1, rfl⟩).elim, (hw ⟨2, rfl⟩).elim, rfl]
  have integrableGtSub_3 : ∀ v, ∃ r, BinaryForms.IsIntegerStepWithin (![z₀, z₁, existsEqNegOfNatSmul] v) r := fun v => ⟨_, hz ▸ D.int v⟩
  have aevalEqCoeff_2 : ∀ {s : ℚ × ℚ}, s ≠ 0 → supportMonomialData_3 hM (onePoint_2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] s = D.saturatedFiltration.fiber s := fun hs => by
    rw [← hz]
    exact supportMonomialDataEq hM D (onePoint_2 ℚ) (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
  have statement_eq_proof_type := dataIdentityHsEq hM injectiveOnePoint integrableGtSub_3 hp (s' := (0, 1)) (by simp)
  rw [aevalEqCoeff_2 hp] at statement_eq_proof_type
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ (finCasesSupportMonomial ha hac _ ρ h), ← statement_eq_proof_type, ← drop]
  linarith [dist_triangle (E.saturatedFiltration.fiber (1, -1)) (E₀.saturatedFiltration.fiber (1, -1)) 0,
    show RadialMetricAction.radius (E.saturatedFiltration.fiber (1, -1)) = dist (E.saturatedFiltration.fiber (1, -1)) 0 from rfl,
    show RadialMetricAction.radius (E₀.saturatedFiltration.fiber (1, -1)) = dist (E₀.saturatedFiltration.fiber (1, -1)) 0 from rfl]

theorem supportMonomial_32 (z : Fin 4 → M.F) (ρ h) :
    BinaryForms.IsIntegerStepWithin ((castAddEqV ha hac z ρ h).ringHomBound (1, -1)) (∑ v, ρ v) := by
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ (finCasesSupportMonomial ha hac z ρ h)]
  exact BinaryForms.Data.onePointInfty _ (by simp)

theorem supportMonomialLeSupp {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} (hubImpl : d.SupportMonomialDataCondition C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ existsEqNegOfNatSmul y : A.M.F} {ρ₀ ρ₁ : ℕ} (hOneBound_25 : 1 ≤ ρ₀) (hSizeLePow : 1 ≤ ρ₁)
    (fin : ∀ v, A.IsFiniteStepGenerated (![z₀, z₁, existsEqNegOfNatSmul, y] v)) (int : ∀ v, BinaryForms.IsIntegerStepWithin (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition A) : ∃ h' : A.M.F, A.IsFiniteStepGenerated h' ∧ BinaryForms.IsIntegerStepWithin h' (3 * ρ₀ + ρ₁) ∧
      RadialMetricAction.radius h'.shiftByNegFirstMoment ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.suppLog ν y + A.mvPolynomialInProof_4 a y z₀ + A.mvPolynomialInProof_4 b y z₁ + A.mvPolynomialInProof_4 c y existsEqNegOfNatSmul + d.logBound_16 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (RadialMetricAction.radius y.shiftByNegFirstMoment * (RadialMetricAction.radius (supportMonomialData_3 A.mass (onePoint_2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RadialMetricAction.radius y) +
          9 * ρ₁ ^ 2) + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - d.suppLog ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hsum, hcop⟩ := h
  have hac : a < c := by omega
  set E := castAddEqV ha hac _ _ int
  set h' := E.ringHomBound (1, -1)
  have hCardLeR : E.sumR = 3 * ρ₀ + ρ₁ := by
    simp [BinaryForms.Data.sumR, E, castAddEqV, Fin.sum_univ_four]
    ring
  have lab : BinaryForms.IsIntegerStepWithin h' (3 * ρ₀ + ρ₁) := by
    have := supportMonomial_32 ha hac _ _ int
    simp only [Fin.sum_univ_four] at this
    convert this using 1
    simp
    ring
  have hMassIdentity : RadialMetricAction.radius h' ≤ RadialMetricAction.radius (supportMonomialData_3 A.mass (onePoint_2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RadialMetricAction.radius y :=
    onePointBound ha hac A.mass _ int
  have dBound_7 : RadialMetricAction.radius h'.shiftByNegFirstMoment ≤ RadialMetricAction.radius h' := L2Filtration.rBound_2 (L := A.M.Sub Unit) A.mass _
  refine ⟨h', ArithmeticGaussianGeometry.imageSubset E fin _, lab, dBound_7.trans (lowPowBoundLe A.mass lab), fun hν => ?_⟩
  have key : -d.suppLog ν y + A.mvPolynomialInProof_4 a y z₀ + A.mvPolynomialInProof_4 b y z₁ + A.mvPolynomialInProof_4 c y existsEqNegOfNatSmul + d.logBound_16 y z₀ ρ₁ ρ₀ (c / a) ≤
      Real.log c * RadialMetricAction.radius y.shiftByNegFirstMoment * RadialMetricAction.radius h'.shiftByNegFirstMoment + 9 * ρ₁ ^ 2 * Real.log c +
        (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - d.suppLog ν h' + C * E.sumR ^ 3 * Real.log (2 * E.sumR) :=
    hubImpl a b c E ρ₀ ρ₁ ν ha hab hsum hcop hOneBound_25 hSizeLePow fin rfl (finCasesGt_3 ha hac _ _ _) hν
  rw [hCardLeR] at key
  have matrixEqFinitePlace : Real.log c * RadialMetricAction.radius y.shiftByNegFirstMoment * RadialMetricAction.radius h'.shiftByNegFirstMoment ≤
      Real.log c *
        (RadialMetricAction.radius y.shiftByNegFirstMoment * (RadialMetricAction.radius (supportMonomialData_3 A.mass (onePoint_2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RadialMetricAction.radius y)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dBound_7.trans hMassIdentity) (valueNonneg _))
      (Real.log_natCast_nonneg c)
  linarith

end ArithmeticProofFramework.Ultralimits
