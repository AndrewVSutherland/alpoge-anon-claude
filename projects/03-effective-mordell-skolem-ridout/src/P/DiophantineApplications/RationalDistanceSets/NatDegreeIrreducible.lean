module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition3

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open Polynomial Module Corollaries.Curves

private theorem powNeF {f g : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    g ^ 2 ≠ f := by
  rintro rfl
  rw [natDegree_pow, natDegree_eq_zero_of_isUnit (hf g (sq g).symm.dvd)] at hd
  exact hd.false

private theorem irreducibleInProof_13 {f : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (X ^ 2 - C f : ℚ[X][X]) := by
  have hm : (X ^ 2 - C f : ℚ[X][X]).Monic := monic_X_pow_sub_C f two_ne_zero
  have h2 : (X ^ 2 - C f : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by rw [h2]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hg
  exact powNeF hf hd hg

private theorem degreeLe_15 {f : ℚ[X]} (hf : f.natDegree = 6) :
    DegreeLe (X ^ 2 - C f : ℚ[X][X]) 6 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; norm_num, fun i => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem evalEvalEqEval_3 (f : ℚ[X]) :
    {p : ℚ × ℚ | (X ^ 2 - C f : ℚ[X][X]).evalEval p.1 p.2 = 0} = evalInProof_7 2 f := by
  ext p
  simp [evalInProof_7, sub_eq_zero, evalEval_C]

theorem natDegreeIrreducible : CorollariesCondition_46 := by
  intro hclosedInProof_6 conjHpreimageSub G depInProof_137 f hf hsq
  have hd : 0 < f.natDegree := by omega
  obtain ⟨K, _, _, t, y, hm⟩ := hclosedInProof_6 ℚ (X ^ 2 - C f) (irreducibleInProof_13 hsq hd)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨hc, hg⟩ := conjHpreimageSub ℚ K f t y hsq hf hm
  have h := depInProof_137 6 ℚ K (X ^ 2 - C f) t y hc hg hm (degreeLe_15 hf)
    (monic_X_pow_sub_C f two_ne_zero).isPrimitive
  rwa [evalEvalEqEval_3, finrank_self] at h

end Corollaries.RationalDistanceSets
