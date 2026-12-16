module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.SubmoduleSystemIdentity
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.EHp
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

def supportMonomialData_4 (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (R : Fin k → ℕ) (h : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (R v)) :
    BinaryForms.Data A.M k where
  g := E.g
  det := E.det
  pairwise_point_ne := E.pairwise_point_ne
  z := E.z
  R := R
  int := h

theorem supportMonomialDataEq_2 (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (R : Fin k → ℕ) (h : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (R v))
    (h₀ : E.subalgebraMvPolynomial (0, 1)) : (supportMonomialData_4 E R h).ringHomBound (0, 1) = E.ringHomBound (0, 1) := by
  have h₀' : (supportMonomialData_4 E R h).subalgebraMvPolynomial (0, 1) := h₀
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ h₀', ← BinaryForms.Data.stepIdentityUnusedVariablesEq _ h₀]
  have key := BinaryForms.natAbsIdentity_4 E.toData (supportMonomialData_4 E R h) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [supportMonomialData_4]⟩) (fun v => by simp [supportMonomialData_4])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : ℚ), (1 : ℚ)) 1 one_ne_zero
  simpa using key

theorem mulIdentity_448 (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (n * s v)) (e : ℕ) :
    (supportMonomialData_4 E (fun v => n * s v) h).sections e = subInProof_20 E s n e := by
  simp only [BinaryForms.Data.sections, subInProof_20, subInProof_26, supportMonomialData_4]
  push_cast
  rfl


theorem stepEqSubmoduleSystem (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (n * s v)) (j : ℕ) :
    (E.ringHomBound (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : ℚ), (1 : ℚ)) (j + 1)) (subInProof_20 E s n (j + 1)) := by
  have h₀' : (supportMonomialData_4 E (fun v => n * s v) h).subalgebraMvPolynomial (0, 1) := h₀
  have key := RedDisjointEmptyLeftTheory.stepEqAdd (supportMonomialData_4 E (fun v => n * s v) h) h₀' j
  rw [supportMonomialDataEq_2 E _ h h₀, mulIdentity_448] at key
  have hCardLeR : ((supportMonomialData_4 E (fun v => n * s v) h).sumR : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [BinaryForms.Data.sumR, supportMonomialData_4, Finset.mul_sum]
  rw [hCardLeR] at key
  exact key

theorem submoduleSystemEqStep (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : PrimeNeZeroCondition_2 E s W) {N : ℕ} (hN : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : ℚ), (1 : ℚ)) e) (subInProof_20 E s ((N : ℤ) - t) e) =
        (E.ringHomBound (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (stepEqSubmoduleSystem E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have hvImpl := submoduleSystemIdentity_10 E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at hvImpl
    rw [← hvImpl, ih (by omega)]
    congr 1
    push_cast
    ring

theorem imageSubsetFin (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) : A.IsFiniteStepGenerated (E.ringHomBound (0, 1)) :=
  ArithmeticGaussianGeometry.imageSubset E.toData E.fin ((0 : ℚ), (1 : ℚ))

theorem supportMonomial_14 (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (m * s v)) : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) (m * ∑ v, s v) := by
  have key := BinaryForms.Data.onePointInfty (supportMonomialData_4 E (fun v => m * s v) hm) (p := ((0 : ℚ), (1 : ℚ)))
    (by simp)
  have h₀' : (supportMonomialData_4 E (fun v => m * s v) hm).subalgebraMvPolynomial (0, 1) := h₀
  rw [BinaryForms.Data.stepIdentityUnusedVariablesEq _ h₀', supportMonomialDataEq_2 E _ hm h₀] at key
  have hCardLeR : (supportMonomialData_4 E (fun v => m * s v) hm).sumR = m * ∑ v, s v := by
    simp [BinaryForms.Data.sumR, supportMonomialData_4, Finset.mul_sum]
  rwa [hCardLeR] at key

theorem iocIdentity_9 (d : ArakelovDegree A) {y : A.M.F} (hy : A.IsFiniteStepGenerated y) {R : ℕ} (hR : BinaryForms.IsIntegerStepWithin y R) :
    d.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  rw [← d.trivIdentity, d.iocIdentity_2 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv A) hy hR]
  simp [d.trivEqDeg]

end ZeroFreeHalfPlane
