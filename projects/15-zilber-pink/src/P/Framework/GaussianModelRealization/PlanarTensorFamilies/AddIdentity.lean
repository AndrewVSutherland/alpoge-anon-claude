module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules3

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory

variable {C R A B : Type}

theorem aIdentity_100 (a : Tag C) : a.existsCharZeroIsAlgClosed.existsCharZeroIsAlgClosed = a := Tag.ext rfl (neg_neg a.h)

theorem matrixTransposeTransposeEq (r : CardMonoCondition C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) : r.matrixGeneralLinearGroup.matrixGeneralLinearGroup.N b a m = r.N b a m := by
  simp only [PreorderMatrixColTagData.tagIdentity, Function.comp_def, aIdentity_100, Matrix.transpose_transpose]

theorem tagTranspose_2 {r : CardMonoCondition C R} {τ t₀ : R} (h : r.TagMatrixCondition_2 τ t₀) : r.matrixGeneralLinearGroup.TagMatrixCondition τ t₀ := by
  intro ι κ _ _ b a m x
  have e (u : R) : Tag.existsCharZeroIsAlgClosed ∘ (fun o : Option ι => o.elim ⟨u, x⟩ a) =
      fun o => o.elim ⟨u, -x⟩ (Tag.existsCharZeroIsAlgClosed ∘ a) := by
    funext o; cases o <;> rfl
  rw [PreorderMatrixColTagData.tagIdentity, PreorderMatrixColTagData.tagIdentity, e, e]
  exact h _ _ _ _

theorem tagEq_3 (e : mvPolynomialMatrix A) (c : ℝ) : (e.up c).matrixGeneralLinearGroup = e.matrixGeneralLinearGroup.up c := rfl

theorem evalIffIdentity_5 (e : mvPolynomialMatrix A) (c t : ℝ) : (e.up c).evalIff t = (e.evalIff t).up (t * c) := by
  simp only [mvPolynomialMatrix.up, mvPolynomialMatrix.evalIff, mul_add]; rfl

theorem evalIffIdentity (e : mvPolynomialMatrix A) (s t : ℝ) : (e.evalIff s).evalIff t = e.evalIff (t * s) := by
  simp only [mvPolynomialMatrix.evalIff, smul_smul, mul_assoc]

theorem evalIffIdentity_2 (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (t : ℝ) :
    (e.mul f).evalIff t = (e.evalIff t).mul (f.evalIff t) := by
  simp only [mvPolynomialMatrix.evalIff, mvPolynomialMatrix.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem addIdentity_230 (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (c d : ℝ) :
    (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [mvPolynomialMatrix.up, mvPolynomialMatrix.mul, add_add_add_comm]; rfl

end ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory
