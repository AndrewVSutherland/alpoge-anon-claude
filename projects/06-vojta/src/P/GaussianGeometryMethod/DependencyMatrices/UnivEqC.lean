import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

variable {B σ : Type} [Fintype B] [DecidableEq σ]

theorem topEqZ (top bot : B → σ) (c : B → ℤ) (Z : σ → submoduleInProof_16) (hc : ∀ β, c β = 0) :
    eNNRealIdentity (topBot top bot c) Z = Z := by
  funext α ω
  simp [eNNRealIdentity, topBot, hc]

theorem submoduleEqZ_4 (Z : σ → submoduleInProof_16) (α γ : σ) : submoduleInProof_42 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [submoduleInProof_42]
  · simp [submoduleInProof_42, Function.update_apply, h]

theorem topEqBot_2 (top bot : B → σ) (hs : SubmoduleLiftCondition top bot) (c : B → ℤ) (Z : σ → submoduleInProof_16) (β : B) :
    eNNRealIdentity (topBot top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [eNNRealIdentity, topBot]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]

theorem topEqSubmodule [DecidableEq B] (top bot : B → σ) (hs : SubmoduleLiftCondition top bot) (c : B → ℤ) (Z : σ → submoduleInProof_16) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    eNNRealIdentity (topBot top bot fun β => if β ∈ insert b s then c β else 0) Z =
      submoduleInProof_42 (eNNRealIdentity (topBot top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [submoduleInProof_42, Function.update_self]
    rw [topEqBot_2 top bot hs]
    simp only [eNNRealIdentity, topBot]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [submoduleInProof_42, Function.update_of_ne hα]
    simp only [eNNRealIdentity, topBot]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have hNeInProof : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, hNeInProof]
    · simp [hβ]

theorem univEqC [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp

end Arithmetic.E.RuleSystemTransfer
