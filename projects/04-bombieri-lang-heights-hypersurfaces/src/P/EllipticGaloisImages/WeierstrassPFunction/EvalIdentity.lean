module
public import P.EllipticGaloisImages.WeierstrassPFunction.DerivWeierstrassP

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {ι k : Type*} [Field k]

theorem monicInProof_17 (a : ι → k) (s : Finset ι) : (corollariesInProof_46 a s).Monic :=
  monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2

theorem natDegreeEqCard_4 (a : ι → k) (s : Finset ι) : (corollariesInProof_46 a s).natDegree = 2 * s.card := by
  rw [corollariesInProof_46, natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2]
  simp [mul_comm]

private theorem eraseLeCard (a c d : ι → k) (s : Finset ι) {t : ι} (ht : t ∈ s) :
    ((C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree ≤
      2 * s.card - 1 := by
  have h1 : (C (c t) + C (d t) * (X - C (a t))).natDegree ≤ 1 := by compute_degree
  have h2 : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree = 2 * (s.card - 1) := by
    rw [← Finset.card_erase_of_mem ht]
    exact natDegreeEqCard_4 a (s.erase t)
  have h3 : 0 < s.card := Finset.card_pos.mpr ⟨t, ht⟩
  refine natDegree_mul_le.trans ?_
  omega

private theorem natDegreeEqCard_8 (a : ι → k) (s : Finset ι) :
    (X * corollariesInProof_46 a s).natDegree = 2 * s.card + 1 := by
  rw [monic_X.natDegree_mul (monicInProof_17 a s), natDegree_X, natDegreeEqCard_4, add_comm]

private theorem eraseLtDegree (a c d : ι → k) (s : Finset ι) :
    (∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).degree <
      (X * corollariesInProof_46 a s).degree := by
  refine degree_lt_degree ?_
  rw [natDegreeEqCard_8]
  refine (natDegree_sum_le_of_forall_le _ _ fun t ht => eraseLeCard a c d s ht).trans_lt ?_
  omega

theorem monicInProof_23 (a c d : ι → k) (s : Finset ι) : (eraseInProof_2 a c d s).Monic :=
  (monic_X.mul (monicInProof_17 a s)).add_of_left (eraseLtDegree a c d s)

theorem natDegreeEqCard_5 (a c d : ι → k) (s : Finset ι) :
    (eraseInProof_2 a c d s).natDegree = 2 * s.card + 1 := by
  rw [eraseInProof_2, natDegree_add_eq_left_of_degree_lt (eraseLtDegree a c d s),
    natDegreeEqCard_8]

theorem evalIdentity_181 (a c d : ι → k) (s : Finset ι) {x : k} (hx : ∀ t ∈ s, x ≠ a t) :
    (eraseInProof_2 a c d s).eval x = (corollariesInProof_46 a s).eval x * corollariesInProof_105 a c d s x := by
  have hD : ∀ t ∈ s,
      (corollariesInProof_46 a s).eval x = (∏ u ∈ s.erase t, (x - a u) ^ 2) * (x - a t) ^ 2 := by
    intro t ht
    simp only [corollariesInProof_46, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [Finset.prod_erase_mul _ _ ht]
  simp only [eraseInProof_2, corollariesInProof_105, eval_add, eval_mul, eval_X, eval_finsetSum, eval_prod, eval_pow,
    eval_sub, eval_C]
  rw [mul_add, mul_comm (eval x (corollariesInProof_46 a s)) x, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x - a t ≠ 0 := sub_ne_zero.mpr (hx t ht)
  rw [hD t ht]
  field_simp

end Corollaries.LargeModPImage
