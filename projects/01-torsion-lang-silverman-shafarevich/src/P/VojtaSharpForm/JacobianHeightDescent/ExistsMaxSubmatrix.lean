module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCutOutInWeightCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.CutOutInWeightImpl.MatrixLinearIndependentCondition_4
open Matrix Module

namespace AbsoluteValueMatrixCondition_9

variable {F ι β : Type} [Field F]

theorem submatrixNeZero [Fintype ι] [Fintype β] [DecidableEq β] (A : Matrix ι β F)
    (hA : A.rank = Fintype.card β) : ∃ f : β → ι, (A.submatrix f id).det ≠ 0 := by
  have htop : Submodule.span F (Set.range A.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_row, hA, Module.finrank_fintype_fun_eq_card])
  obtain ⟨κ, a, -, hspanImpl, hli⟩ := exists_linearIndependent' F A.row
  let b : Basis κ F (β → F) := Basis.mk hli (hspanImpl.trans htop).ge
  let e : κ ≃ β := b.indexEquiv (Pi.basisFun F β)
  refine ⟨a ∘ e.symm, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent F fun i => (A.submatrix (a ∘ e.symm) id) i :=
    hli.comp e.symm e.symm.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp linearIndependentInProof_54)).ne_zero

theorem injectiveInProof_16 [Fintype β] [DecidableEq β] (A : Matrix ι β F) (f : β → ι)
    (hf : (A.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro j k hjk
  by_contra hNeInProof
  exact hf (det_zero_of_row_eq hNeInProof (by ext l; simp [hjk]))

theorem mulEqUpdateRow [Fintype β] [DecidableEq β] (A : Matrix ι β F) (M : Matrix β β F) (i : ι) (j : β) :
    (A * M⁻¹) i j = (M.updateRow j (A i)).det / M.det := by
  have h1 : (A * M.adjugate) i j = (M.updateRow j (A i)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1, div_eq_inv_mul]

theorem submatrixLeOne_3 [Fintype β] [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F) (f : β → ι)
    (hmax : ∀ g : β → ι, w (A.submatrix g id).det ≤ w (A.submatrix f id).det)
    (hNeInProof : (A.submatrix f id).det ≠ 0) (i : ι) (j : β) : w ((A * (A.submatrix f id)⁻¹) i j) ≤ 1 := by
  have hupImpl : (A.submatrix f id).updateRow j (A i) = A.submatrix (Function.update f j i) id := by
    ext k l
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [mulEqUpdateRow, map_div₀, hupImpl, div_le_one (w.pos hNeInProof)]
  exact hmax _

end AbsoluteValueMatrixCondition_9

open AbsoluteValueMatrixCondition_9 in
theorem existsMaxSubmatrix_2 : AbsoluteValueMatrixCondition_9 := by
  intro F ι β _ _ _ _ _ w A hA
  obtain ⟨f₀, hf₀⟩ := submatrixNeZero A hA
  have : Nonempty (β → ι) := ⟨f₀⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : β → ι => w (A.submatrix f id).det
  have hNeInProof : (A.submatrix f id).det ≠ 0 := w.pos_iff.mp ((w.pos hf₀).trans_le (hf f₀))
  refine ⟨⟨f, injectiveInProof_16 A f hNeInProof⟩, A * (A.submatrix f id)⁻¹, hNeInProof, ?_,
    submatrixLeOne_3 w A f hf hNeInProof⟩
  change A = A * (A.submatrix f id)⁻¹ * A.submatrix f id
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNeInProof), Matrix.mul_one]

end Arithmetic.V.SharpForm.CutOutInWeightImpl.MatrixLinearIndependentCondition_4
