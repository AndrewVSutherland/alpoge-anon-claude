module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.RationalMapPullbacks.ValMkTransport
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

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

theorem submoduleSystemIdentity_37 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : L}
    (hNeInProof : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix α β e) (subInProof_26 E v a (e + 1)) = subInProof_26 E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have e3Impl : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [e3Impl]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm hNeInProof))
  show SubmoduleSystem.Sub.comap _ (SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) (e + 1)) (subInProof_97 (E.z v) a (e + 1))) =
    SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) e) (subInProof_97 (E.z v) a e)
  rw [submoduleSystemIdentity_14 hg, submoduleSystemIdentity_23 _ _ _ _ hb]

open Polynomial in
theorem addEqSubmoduleSystem (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (hvImpl : E.g v 0 1 ≠ 0) (a : ℤ) (i : ℕ) :
    ∀ m e : ℕ, m + i = e →
      SubmoduleSystem.Sub.comap (BinaryForms.polyMulMatrix (X ^ i : L[X]) m e) (subInProof_26 E v a e) = subInProof_26 E v a m := by
  induction i with
  | zero =>
    intro m e hme
    subst hme
    simp [BinaryForms.ComapEqTruncTheory.oneIdentity_11]
  | succ i ih =>
    intro m e hme
    subst hme
    have hp : (X : L[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← BinaryForms.ComapEqTruncTheory.eIdentity_2 (X ^ i) hp, ← SubmoduleSystem.Sub.comapEqV,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : BinaryForms.polyMulMatrix (X : L[X]) m (m + 1) = BinaryForms.linearMulMatrix (1 : L) 0 m := by
      rw [BinaryForms.matrixIdentity_30]; simp
    rw [hl]
    exact submoduleSystemIdentity_37 E v a m (by simpa using hvImpl)

open Polynomial in
theorem subIdentity_31 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (s : Fin k → ℕ) (n : ℤ) {e i : ℕ} (hi : i ≤ e) :
    subInProof_59 h i (subInProof_20 E s n e) = subInProof_20 E s n (e - i) := by
  have hc : (toF (BinaryForms.polyMulMatrix (X ^ i : (𝓞 L)[X]) (e - i) e) : Matrix (Fin e) (Fin (e - i)) L) =
      BinaryForms.polyMulMatrix (X ^ i : L[X]) (e - i) e := by
    change (BinaryForms.polyMulMatrix (X ^ i : (𝓞 L)[X]) (e - i) e).map (algebraMap (𝓞 L) L) = _
    rw [BinaryForms.matrixIdentity_66]
    simp
  unfold subInProof_59 subInProof_20
  rw [hc, FiniteMassSubmoduleSystem.comap_iInfImpl]
  refine iInf_congr fun v => ?_
  have hvImpl : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [BinaryForms.Data.natDegreeNeEval] using this
  exact addEqSubmoduleSystem E v hvImpl _ i (e - i) e (Nat.sub_add_cancel hi)

end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
