import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems
open _root_.Arithmetic.MilnorWood.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma orderDualNumberEq (hW : ForAllDataGenCondition) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.DualNumberInProof (d + 2)))
    (h : ∀ v i, subalgebraMatrixInl ε v (φ (gen i)) = subalgebraMatrixInl ε' v (φ (gen i))) (v : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε v g = subalgebraMatrixInl ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.DualNumberInProof (d + 2)),
      subalgebraMatrixInl η w (x * y) = subalgebraMatrixInl η (subalgebraMatrixInl η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have honeImpl : ∀ (η : Fin (d + 2) → Sym2 V) w, subalgebraMatrixInl η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, honeImpl, honeImpl]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc subalgebraMatrixInl ε v (φ x)⁻¹ = subalgebraMatrixInl ε' (subalgebraMatrixInl ε' (subalgebraMatrixInl ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, honeImpl]
      _ = subalgebraMatrixInl ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, honeImpl]

theorem keyPerm : ArithmeticCondition_594 := by
  intro hTopInProof_2 overIndep_2 hW hC hSC d V _ _ ε π φ ε' hφ hε hVIdentity
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', RedAlgebraMapMapAlgebraMapOnFunData π ψ ∧ (∀ i, ¬(ε'' i).IsDiag) ∧
      NullCondition ψ ε ε'' := by
    refine overIndep_2 (d + 2) _ ⟨1, ε, ?_, hε, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [cardLeAdd, matrixNeNatAbs]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hnd, hcar⟩
      obtain ⟨σ, hσ⟩ := (hTopInProof_2 (d + 2) a b).1 hab
      have hNeInProof : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (matrixGeneralLinearGroup (ε'' a))),
        ((hTopInProof_2 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Sym2.isDiag_map (matrixGeneralLinearGroup (ε'' i)).injective]
          exact hnd b
        · by_cases hib : i = b
          · subst hib
            rw [Function.update_of_ne hia, Function.update_self]
            exact hnd a
          · rw [Function.update_of_ne hia, Function.update_of_ne hib]
            exact hnd i
      · refine ((hC d V ε).2.1 ψ ε'' hcar).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
        · rw [Function.update_of_ne hNeInProof.symm, Function.update_self]
        · rw [Function.update_self]
        · intro i hia hib
          rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hnd, hcar⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have shrinkInProof : ∀ v g, subalgebraMatrixInl ε' v g = subalgebraMatrixInl ε'' v g := by
    refine orderDualNumberEq hW φ fun v i => ?_
    rw [hVIdentity v i, (hcar.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have hLeast : ∀ i, matrixGeneralLinearGroup (ε' i) = matrixGeneralLinearGroup (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, shrinkInProof]
  rw [(hC d V ε'').2.2 ε' hnd hLeast]
  exact hcar

end Arithmetic.MilnorWood.TranspositionSystems
