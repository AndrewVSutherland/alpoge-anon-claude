import P.AbcRelativeForms.FinitePlaceNorms.BelowFinitePlace

namespace Arithmetic.RelativeForm

theorem matrixDetApply_3 : AbsoluteValueMatrixCondition_8 := by
  intro L _ v s N b hvImpl hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := hvImpl.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  have hLtInProof_10 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, hLtInProof_10, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end Arithmetic.RelativeForm
