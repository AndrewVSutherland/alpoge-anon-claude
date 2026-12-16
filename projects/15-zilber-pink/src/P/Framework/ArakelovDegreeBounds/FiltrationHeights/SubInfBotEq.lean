module

public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem comapSubmoduleSel (e : κ ≃ ι) (X : M.Sub κ) : rank (M := M) (X.comap (selImpl R e)) = rank X := by
  have hbot : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (selImpl R e) (⊥ : M.Sub κ) = ⊥ := by
    ext x
    simp only [comapSubmoduleIff_2, subEqBot_3, Submodule.mem_bot]
    refine ⟨fun hx => funext fun i => ?_, fun hx => by subst hx; rfl⟩
    simpa using congrFun hx (e.symm i)
  have htop : SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) (selImpl R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp only [selIff, subEqTop_6, Submodule.mem_top, true_and, iff_true]
    exact ⟨y ∘ e.symm, by ext; simp⟩
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl R e), comapSubmoduleEqSub, htop, top_inf_eq, hbot, inf_bot_eq, rank_bot, add_zero]

omit [Fintype κ] in
theorem iffIInfLeOfFinite [Finite κ] {S : κ → M.Sub ι} {y} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact infIff.trans (by simp)

theorem subInfBotEq {t : Matrix κ ι R} (h : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) t ⊥ = ⊥)
    (A : M.Sub ι) : rank (M := M) (A.map t) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, h, inf_bot_eq, rank_bot, add_zero]

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
