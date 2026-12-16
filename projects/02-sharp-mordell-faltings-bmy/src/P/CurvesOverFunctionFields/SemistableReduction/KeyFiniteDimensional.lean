import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem keyFiniteDimensional : ArithmeticCondition_209 := by
  intro hA hX hG hL hN L Ω F _ _ _ _ _ b hb K _ _ _ _ _ ι _ v w₀ h₀ hvImpl
  have key : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra K E] [Algebra F E] [IsScalarTower Ω K E]
      [IsScalarTower K F E] [FiniteDimensional K E] [IsGalois K E], PeriodPairMatrixPrimData w₀ (univSup_5 v) (⊤ : Submodule K F) := by
    intro E _ _ _ _ _ _ _ _
    obtain ⟨n, u, hu, hl⟩ := hL L Ω E b hb K w₀ h₀
    have weierstrassPIdentity := hN L Ω E b hb K _ u w₀ hu (fun i => hG L Ω E b hb K w₀ _ h₀ ((hl _).2 ⟨i, rfl⟩)) hl
    let φ := (IsScalarTower.toAlgHom K F E).toLinearMap
    have inj : Function.Injective φ := (algebraMap F E).injective
    have nm : ∀ a, univSup_5 u (φ a) = univSup_5 v a := fun a => by
      refine le_antisymm (univSupIff.2 fun j => ?_) (univSupIff.2 fun i => ?_)
      · obtain ⟨i, hi⟩ := (hvImpl ((u j).comap (algebraMap F E))).1 fun r => by
          rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply, (hl _).2 ⟨j, rfl⟩]
        exact (DFunLike.congr_fun hi a).ge.trans (leRflLe_2 v a i)
      · have := Algebra.IsAlgebraic.tower_top (K := K) F (A := E)
        obtain ⟨w, hw⟩ := hX F E (v i)
        obtain ⟨j, rfl⟩ := (hl w).1 fun r => by rw [IsScalarTower.algebraMap_apply K F E, hw, (hvImpl _).2 ⟨i, rfl⟩]
        exact (hw a).ge.trans (leRflLe_2 u _ j)
    obtain ⟨r, s, e, e', h1, -, h2⟩ := (hA.norm K E E w₀).sub _ _ (LinearMap.range φ) weierstrassPIdentity le_top
    have : ∀ j, ∃ a, φ a = e j := fun j => h1.le (Submodule.subset_span ⟨j, rfl⟩)
    choose ε hε using this
    refine ⟨r, ε, Submodule.map_injective_of_injective inj ?_, fun a => ?_⟩
    · rw [Submodule.map_span, Submodule.map_top, ← h1, ← Set.range_comp]
      exact congrArg _ (congrArg _ (funext hε))
    · have h3 := h2 (Fin.append a 0)
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        add_zero, ← hε, ← map_smul, ← map_sum, nm] at h3
      rw [h3]
      refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun j _ => ?_)
      · refine Fin.addCases (fun j => ?_) (fun j => by simp) j
        rw [Fin.append_left]
        exact Finset.le_sup (f := fun j => w₀ (a j)) (Finset.mem_univ j)
      · exact (Finset.le_sup (f := fun j => w₀ (Fin.append a 0 j)) (Finset.mem_univ (Fin.castAdd s j))).trans'
          (by simp)
  have := hb.char
  have : CharZero K := charZero_of_injective_ringHom ((algebraMap Ω K).comp (algebraMap L Ω)).injective
  have := IsAlgClosure.ofAlgebraic K F (AlgebraicClosure F)
  have : IsGalois K (normalClosure K F (AlgebraicClosure F)) := {}
  exact key (normalClosure K F (AlgebraicClosure F))

end Arithmetic.FunctionFieldCurves.NodalReduction
