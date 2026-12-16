import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E.RuleSystemTransfer (SubmoduleLiftCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem depGt_4 {ι : Type} {dep : ι → ℕ} :
    SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem subMembershipGt {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : FamElimInrDepNilData dep → ℝ≥0)
    (ξ : ℝ≥0) (β : FamElimInrDepNilData dep) (hst : s β ≤ t β) (l : ℕ) :
    subMembership (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      subMembership (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold subMembership
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem depMatrixDep : DepConditionCondition_11 := by
  intro arithmeticCondition_166 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : matrixDep_4 K dep z' = matrixInProof_31 (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.FamElimInrDepNilData.submatrixIdentity β)) - K.val (z (G.FamElimInrDepNilData.submatrixIdentity β)))
      (matrixDep_4 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [matrixDep_4, G.finrankIdentity, matrixInProof_31]
      simp
      ring
    · simp [matrixDep_4, G.finrankIdentity, matrixInProof_31]
  rw [hfr]
  refine ((arithmeticCondition_166 K hK F (matrixDep_4 K dep z)).mvPolynomialDvdAeval (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep))
    (fun β => (β, true)) _ _ y e i m depGt_4 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (subMembershipGt s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
