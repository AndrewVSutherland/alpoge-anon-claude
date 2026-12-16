module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ImageSubset
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubEqTop
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace IsGaloisSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem submoduleSystemFin (E : h.SupportMonomialDataMatrixExtData k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.IsStepGenerated (subInProof_20 E s n e) := by
  unfold subInProof_20 subInProof_26
  exact BinaryForms.DetFinTwoValSuccTheory.submoduleSystemSub fun v =>
    SubmoduleSystem.GeneratedBy.map _ (BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => (E.fin v).2 _)

theorem topIdentity_17 (E : h.SupportMonomialDataMatrixExtData k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (m * s v)) (e : ℕ) : subInProof_20 E s (-(m : ℤ)) e = ⊤ := by
  simp only [subInProof_20, subInProof_26]
  refine iInf_eq_top.mpr fun v => ?_
  have hstepImpl : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [hstepImpl, BinaryForms.subEqTop]
  apply SubmoduleSystem.Sub.subEqTop_10
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (BinaryForms.matrixNeZero_2 (E.det v) e)

def supportMonomialData_4 (E : h.SupportMonomialDataMatrixExtData k) (R : Fin k → ℕ) (hR : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (R v)) : BinaryForms.Data h.W.M k where
  g := E.g
  det := E.det
  pairwise_point_ne := E.pairwise_point_ne
  z := E.z
  R := R
  int := hR

theorem supportMonomialDataEq_2 (E : h.SupportMonomialDataMatrixExtData k) (R : Fin k → ℕ) (hR : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (R v))
    (h₀ : E.subalgebraMvPolynomial (0, 1)) : (supportMonomialData_4 E R hR).ringHomBound (0, 1) = E.ringHomBound (0, 1) := by
  have h₀' : (supportMonomialData_4 E R hR).subalgebraMvPolynomial (0, 1) := h₀
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ h₀', ← BinaryForms.Data.stepIdentityUnusedVariablesEq _ h₀]
  have key := BinaryForms.natAbsIdentity_4 E.toData (supportMonomialData_4 E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [supportMonomialData_4]⟩) (fun v => by simp [supportMonomialData_4])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem imageSubsetFin (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) : h.RangeStepCondition (E.ringHomBound (0, 1)) := by
  exact OneLeIsGaloisTheory.imageSubset h E h₀

theorem supportMonomial_14 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (m * s v)) : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) (m * ∑ v, s v) := by
  have key := BinaryForms.Data.onePointInfty (supportMonomialData_4 E (fun v => m * s v) hm) (p := ((0 : L), (1 : L)))
    (by simp)
  have h₀' : (supportMonomialData_4 E (fun v => m * s v) hm).subalgebraMvPolynomial (0, 1) := h₀
  rw [BinaryForms.Data.stepIdentityUnusedVariablesEq _ h₀', supportMonomialDataEq_2 E _ hm h₀] at key
  have hCardLeR : (supportMonomialData_4 E (fun v => m * s v) hm).sumR = m * ∑ v, s v := by
    simp [BinaryForms.Data.sumR, supportMonomialData_4, Finset.mul_sum]
  rwa [hCardLeR] at key

theorem stepEqZero {y : h.W.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.onePoint (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, h.subEqZero_7]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, h.subEqZero_8]

theorem heightEqIoc {y : h.W.M.F} (hy : h.RangeStepCondition y) {R : ℕ} (hR : BinaryForms.IsIntegerStepWithin y R) :
    h.heightImpl y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.onePoint (y.step i) := by
  show -∫ a, h.onePoint (y.step a) = _
  rw [hR.stepEqIoc (fun S => h.onePoint S) h.subEqZero_8 h.subEqZero_7]

theorem oneBound_106 (S : h.W.M.Sub Unit) : FiniteMassSubmoduleSystem.rank S ≤ 1 := by
  calc _ ≤ FiniteMassSubmoduleSystem.rank (⊤ : h.W.M.Sub Unit) := FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
    _ = 1 := by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, h.W.mass]; simp

end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
