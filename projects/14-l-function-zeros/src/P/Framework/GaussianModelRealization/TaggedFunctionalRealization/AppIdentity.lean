module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Matrix Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {M N : SubmoduleSystem.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem mulIdentity_217 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    (detNeZero_2 q U).map p = detNeZero_2 (p * q) U := by
  rw [detNeZero_2, apply_sup_eq_sup_comp _ (subDirectSumSubmodules p) (subEqBot_2 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Sub.scalarColumnImageIdentity_3]
  congr 1

theorem matrixIdentity_68 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    detNeZero_2 (fromCols q q') (Sum.elim U U') = detNeZero_2 q U ⊔ detNeZero_2 q' U' := by
  rw [detNeZero_2, ← univ_disjSum_univ, sup_disjSum]; rfl

theorem matrixIdentity_65 [DecidableEq κ] (K : κ → M.Sub Unit) :
    detNeZero_2 (1 : Matrix κ κ ℚ) K = mvPolynomialIffEval (1 : Matrix κ κ ℚ) K := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => Finset.le_inf fun j _ => ?_
    refine Sub.comapSubmoduleIff_3.1 ((Sub.scalarColumnImageIdentity_3 _ _ _).le.trans ?_)
    rw [Sub.columnImage.eq_1]
    by_cases h : j = k
    · subst h
      convert (Sub.matrixEqS (K j)).le using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · convert bot_le
      convert matrixEqBot (K k) using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, h]
  · refine univLeB (fun j => of fun _ m => (1 : Matrix κ κ ℚ) j m)
      (fun j => of fun m _ => (1 : Matrix κ κ ℚ) m j) ?_ fun j => ?_
    · ext m n; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
    · exact (Sub.columnImage.eq_1 _ _).symm.le.trans
        (Finset.le_sup (f := fun k => Sub.columnImage (fun m => (1 : Matrix κ κ ℚ) m k) (K k)) (mem_univ j))

theorem comapSubmoduleEqMul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (mvPolynomialIffEval p K).comap q = mvPolynomialIffEval (p * q) K := by
  rw [mvPolynomialIffEval, apply_inf_eq_inf_comp _ (comapSubmoduleIdentity_3 q) (subEqTop_2 q)]
  refine Finset.inf_congr rfl fun k _ => ?_
  exact (Sub.comapEqV _ q (K k)).trans (by congr 1)

theorem appIdentity_30 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (detNeZero_2 q U) = detNeZero_2 q (φ.app Unit ∘ U) := by
  simp [detNeZero_2, map_finset_sup, Hom.appIdentity_6, Function.comp_def]

theorem appIdentity_24 (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (mvPolynomialIffEval p K) = mvPolynomialIffEval p (φ.app Unit ∘ K) := by
  simp only [mvPolynomialIffEval, map_finset_inf]
  exact Finset.inf_congr rfl fun k _ => φ.app_comap _ _

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
