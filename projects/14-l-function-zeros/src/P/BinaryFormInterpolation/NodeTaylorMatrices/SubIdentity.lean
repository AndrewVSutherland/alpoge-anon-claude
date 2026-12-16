module

public import P.BinaryFormInterpolation.RationalMapPullbacks.SubmoduleSystemLeAdd
public import P.BinaryFormInterpolation.NodeTaylorMatrices.ClogDeg
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

open Polynomial in
theorem addEqSubmoduleSystem_2 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (v : Fin k) (hvImpl : E.g v 0 1 ≠ 0)
    (a : ℤ) (i : ℕ) : ∀ m e : ℕ, m + i = e →
      SubmoduleSystem.Sub.comap (BinaryForms.polyMulMatrix (X ^ i : ℚ[X]) m e) (subInProof_26 E v a e) = subInProof_26 E v a m := by
  induction i with
  | zero =>
    intro m e h
    subst h
    simp [BinaryForms.ComapEqTruncTheory.oneIdentity_11]
  | succ i ih =>
    intro m e h
    subst h
    have hp : (X : ℚ[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← BinaryForms.ComapEqTruncTheory.eIdentity_2 (X ^ i) hp, ← SubmoduleSystem.Sub.comapEqV,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : BinaryForms.polyMulMatrix (X : ℚ[X]) m (m + 1) = BinaryForms.linearMulMatrix (1 : ℚ) 0 m := by
      rw [BinaryForms.matrixIdentity_30]; simp
    rw [hl]
    exact submoduleSystemIdentity_38 E v a m (by simpa using hvImpl)

open Polynomial in
theorem subIdentity_31 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (s : Fin k → ℕ) (n : ℤ)
    {e i : ℕ} (hi : i ≤ e) : subInProof_59 i (subInProof_20 E s n e) = subInProof_20 E s n (e - i) := by
  have hc : intMatrixCast ℚ (BinaryForms.polyMulMatrix (X ^ i : ℤ[X]) (e - i) e) = BinaryForms.polyMulMatrix (X ^ i : ℚ[X]) (e - i) e := by
    change (BinaryForms.polyMulMatrix (X ^ i : ℤ[X]) (e - i) e).map (Int.castRingHom ℚ) = _
    rw [BinaryForms.matrixIdentity_66]
    simp
  unfold subInProof_59 subInProof_20
  rw [hc, FiniteMassSubmoduleSystem.comap_iInfImpl]
  refine iInf_congr fun v => ?_
  have hvImpl : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [BinaryForms.Data.natDegreeNeEval] using this
  exact addEqSubmoduleSystem_2 E v hvImpl _ i (e - i) e (Nat.sub_add_cancel hi)

end ZeroFreeHalfPlane
