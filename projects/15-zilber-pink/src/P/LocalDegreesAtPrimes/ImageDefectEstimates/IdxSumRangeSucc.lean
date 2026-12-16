import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

namespace SubmoduleSystemSubCondition_3
variable {A : SubmoduleMaskElimMaskData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem algebraMapIdentity_21 (C : A.MvPolynomialPolynomialConstBallData k R H N z) (v : Fin k) (a b : A.F) : C.E.natDegreeNeEval v (a, b) = a - (N v : A.F) * b := by
  simp [BinaryForms.Data.natDegreeNeEval, C.E.cast v, C.existsIsUnitFactorial v, intMatrixCast, PrimesMassTheory.existsIdealMvPolynomial]
  ring

theorem existsMvPolynomialAeval (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.subalgebraMvPolynomial ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [algebraMapIdentity_21, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem extIffLinearCombination (C : A.MvPolynomialPolynomialConstBallData k R H N z) {a b : A.F} (hp : C.E.subalgebraMvPolynomial (a, b)) : C.E.subalgebraMvPolynomial (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [algebraMapIdentity_21] at h ⊢
    linear_combination -h

theorem mulIdentity_120 (C : A.MvPolynomialPolynomialConstBallData k R H N z) : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]

theorem supportMonomialIdentity_22 (s : A.idealMvPowerSeries) (Q e : ℕ) :
    mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e) = BinaryForms.monomialRow ((s : A.F), (Q : A.F)) e := by
  rw [mvPolynomialFractionRing, BinaryForms.matrixIdentity_69]
  simp

theorem supportMonomialIdentity_15 (s : A.idealMvPowerSeries) (Q e : ℕ) :
    mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e) = BinaryForms.linearMulMatrix (Q : A.F) (-(s : A.F)) e := by
  rw [mvPolynomialFractionRing, BinaryForms.matrixIdentity_130]
  simp

theorem fin (C : A.MvPolynomialPolynomialConstBallData k R H N z) {p : A.F × A.F} (hp : C.E.subalgebraMvPolynomial p) : A.RangeStepCondition (C.E.ringHomBound p) := by
  rw [← C.E.stepIdentityUnusedVariablesEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinaryForms.Data.stepIdentity_4, C.E.isSaturatedIdentity _ hp.1]
  exact SubmoduleSystem.GeneratedBy.map _ (C.E.submoduleSystem_2 (fun v => (C.E.fin v).2) _ _).1

theorem mulGeValuation (C : A.MvPolynomialPolynomialConstBallData k R H N z) {p : A.F × A.F} (hp : C.E.subalgebraMvPolynomial p) : BinaryForms.IsIntegerStepWithin (C.E.ringHomBound p) (k * R) := by
  rw [← C.E.stepIdentityUnusedVariablesEq hp, ← mulIdentity_120 C]
  exact C.E.onePointInfty hp.1

theorem eNNRealLeBall (C : A.MvPolynomialPolynomialConstBallData k R H N z) {p : A.F × A.F} (hp : C.E.subalgebraMvPolynomial p) : (C.E.ringHomBound p).firstMoment = ∑ v, (z v).firstMoment := by
  rw [← C.E.stepIdentityUnusedVariablesEq hp, C.E.sumIdentity_3 hp.1]
  simp [C.lab]

theorem idealEqRingHom (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.sections (j + 1) ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) j)) := by
  have hp := existsMvPolynomialAeval C hs hQ
  rw [supportMonomialIdentity_22, supportMonomialIdentity_15, BinaryForms.submoduleSystemSub_2 hp.1, ← C.E.comapSubmoduleIdentity_5 (extIffLinearCombination C hp) j, SubmoduleSystem.Sub.comapSubmoduleEqSub,
    inf_comm]

theorem supportMonomialEqStep (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.sections (j + 1)).map (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))) =
      (arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := existsMvPolynomialAeval C hs hQ
  have idx : C.E.sectionCoeffCountAt ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [BinaryForms.Data.sectionCoeffCountAt, mulIdentity_120, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [arithmeticAllDegreesForm_2, C.E.stepEqComapDistinct hp, supportMonomialIdentity_22]
  exact congrArg (fun e => (C.E.sections e).map (BinaryForms.monomialRow ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem rangeIdentity_26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rangeEqPow_10 (C : A.MvPolynomialPolynomialConstBallData k R H N z) {p : A.F × A.F} (hp : C.E.subalgebraMvPolynomial p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FiniteMassSubmoduleSystem.rank (C.E.sections j) - j * FiniteMassSubmoduleSystem.rank ((C.E.ringHomBound p).step ((k * R : ℕ) - (j : ℝ)))) =
      radius (C.E.ringHomBound p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.rangeIdentity_12 hp.1, C.E.stepIdentityUnusedVariablesEq hp, mulIdentity_120 C]
  rw [(mulGeValuation C hp).powEqFinrank, A.eNNRealLeMetric, mul_one, Finset.sum_sub_distrib, rangeIdentity_26, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end SubmoduleSystemSubCondition_3

theorem finInProof_8 : SubmoduleSystemSubCondition_3 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := SubmoduleSystemSubCondition_3.existsMvPolynomialAeval C hs hQ
  ⟨SubmoduleSystemSubCondition_3.fin C hp, SubmoduleSystemSubCondition_3.mulGeValuation C hp, SubmoduleSystemSubCondition_3.eNNRealLeBall C hp,
    fun j => ⟨SubmoduleSystemSubCondition_3.idealEqRingHom C hs hQ j, SubmoduleSystemSubCondition_3.supportMonomialEqStep C hs hQ j⟩, SubmoduleSystemSubCondition_3.rangeEqPow_10 C hp⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
