import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finrankIdentityEqTopBot (z : ι → ℤ) (F : matrixInProof_2 dep → submoduleInProof_16) :
    G.finrankIdentity dep z F = eNNRealIdentity (topBot (fun β : FamElimInrDepNilData dep => (β, false)) (fun β => (β, true)) fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.finrankIdentity, eNNRealIdentity, topBot]
  · simp [G.finrankIdentity, eNNRealIdentity, topBot]

theorem depGt_4 : SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

theorem subMembershipGt {n : ℕ} (s t : FamElimInrDepNilData dep → ℝ≥0) (ξ : ℝ≥0) (β : FamElimInrDepNilData dep) (hst : s β ≤ t β) (l : ℕ) :
    subMembership (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ subMembership (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold subMembership
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2

theorem depMatrixDep : DepConditionCondition_11 := by
  intro _ coeUnitOfCoprime A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [finrankIdentityEqTopBot]
  refine coeUnitOfCoprime K (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep)) (fun β => (β, true)) (fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)) F _ y e i m
    depGt_4 fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (subMembershipGt s t ξ β h)
  · exact Or.inl h

end Arithmetic.E.RuleSystemTransfer
