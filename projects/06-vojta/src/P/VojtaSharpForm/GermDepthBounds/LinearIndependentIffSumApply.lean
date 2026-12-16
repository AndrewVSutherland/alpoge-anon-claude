import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory

namespace GermInjectiveCondition

theorem arithmeticPointEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) (p : Prop) [Decidable p] :
    z.val (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs
  · simp only [Arithmetic.V.PointImpl.val, z.A.one_mem, ↓reduceDIte]
    exact z.φ.map_one
  · simp only [Arithmetic.V.PointImpl.val, z.A.zero_mem, ↓reduceDIte]
    exact z.φ.map_zero

end GermInjectiveCondition

theorem linearIndependentIffSumApply : GermInjectiveCondition := by
  intro F _ 𝒢 κ γ e y he hy
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨l, hl⟩ := hy i
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, Germ.mvPolynomialIffEval,
    Matrix.of_apply, Function.comp_apply, hl, 𝒢.dual, he.eq_iff, GermInjectiveCondition.arithmeticPointEq] at h
  simpa [he.eq_iff, hi] using h

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
