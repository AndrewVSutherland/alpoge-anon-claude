module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition2

public section

namespace Arithmetic.AbelianHeights.UniformCechExactness

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma vertexIdentity (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → addMonoidAlgebra_2 ι B)
    (K : Finset ι) (l : κ) (a : ι → ℤ) :
    (addMonoidAlgebraOfCoeff vertex c K l).coeff a = if vertex a ∈ K then 0 else
      (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a :=
  rfl

omit [Fintype ι] in
private lemma filterCardEqFilter_3 (c : Finset ι → κ → addMonoidAlgebra_2 ι B) (J : Finset ι) (l : κ)
    (a : ι → ℤ) :
    (filterCard_2 c J l).coeff a =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (c (J.erase j) l).coeff a := by
  simp only [filterCard_2, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

omit [Fintype ι] in
private lemma filterIdentity_58 {J : Finset ι} {j v : ι} (hj : j ∈ J) (hvImpl : v ∉ J) :
    (-1 : ℤ) ^ (J.filter (· < v)).card * (-1) ^ ((insert v J).filter (· < j)).card =
      -((-1) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < v)).card) := by
  have hOneBound_32 : j ≠ v := fun h => hvImpl (h ▸ hj)
  have hinsImpl : ((insert v J).filter (· < j)).card =
      (J.filter (· < j)).card + if v < j then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp [hvImpl])
    · rfl
  have hEraseIdentity_2 : ((J.erase j).filter (· < v)).card + (if j < v then 1 else 0) =
      (J.filter (· < v)).card := by
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]
  rw [hinsImpl, ← hEraseIdentity_2]
  rcases hOneBound_32.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem vertexAddMonoidAlgebra : LinearOrderVertexCondition := by
  intro ι B κ _ _ _ vertex c
  funext J l
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, filterCardEqFilter_3,
    vertexIdentity]
  by_cases hvImpl : vertex a ∈ J
  · rw [ite_eq_left hvImpl, add_zero, Finset.sum_eq_single_of_mem _ hvImpl]
    · rw [ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase hvImpl, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp), smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
        one_smul]
    · intro j _ hOneBound_32
      rw [ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm hOneBound_32, hvImpl⟩), smul_zero]
  · rw [ite_eq_right hvImpl, Finset.sum_insert hvImpl, Finset.erase_insert hvImpl, Finset.filter_insert,
      ite_eq_right (lt_irrefl _), smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      one_smul, Finset.smul_sum, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero,
      add_zero]
    intro j hj
    have hOneBound_32 : vertex a ≠ j := fun h => hvImpl (h ▸ hj)
    rw [ite_eq_right fun h => hvImpl (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne hOneBound_32,
      smul_smul, smul_smul, filterIdentity_58 hj hvImpl, neg_smul, add_neg_cancel]

end Arithmetic.AbelianHeights.UniformCechExactness
