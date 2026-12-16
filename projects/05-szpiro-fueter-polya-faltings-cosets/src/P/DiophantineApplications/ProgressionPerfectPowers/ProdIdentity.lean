module
public import P.DiophantineApplications.ProgressionPerfectPowers.ProgressionProduct

@[expose] public section

namespace Corollaries

open Polynomial

theorem natDegreeEqCard_2 (s : Finset ℕ) : (∏ t ∈ s, (X + C (t : ℤ))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ fun t _ => monic_X_add_C _,
    Finset.sum_congr rfl fun (t : ℕ) _ => natDegree_X_add_C (t : ℤ)]
  simp

theorem prodMemCastRingHom (s : Finset ℕ) :
    ((∏ t ∈ s, (X + C (t : ℤ))).map (Int.castRingHom ℚ)).Separable := by
  have h : (∏ t ∈ s, (X + C (t : ℤ))).map (Int.castRingHom ℚ) = ∏ t ∈ s, (X - C (-(t : ℚ))) := by
    simp [Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma natDegreeIdentity_37 (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (rangeNatDegree f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [rangeNatDegree, eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

theorem prodIdentity_41 (s : Finset ℕ) (a b : ℤ) :
    rangeNatDegree (∏ t ∈ s, (X + C (t : ℤ))) a b = ∏ t ∈ s, (a + t * b) := by
  have hmonImpl : (∏ t ∈ s, (X + C (t : ℤ))).Monic := monic_prod_of_monic _ _ fun t _ => monic_X_add_C _
  rcases eq_or_ne b 0 with rfl | hb
  · rw [rangeNatDegree, natDegreeEqCard_2, Finset.sum_eq_single s.card]
    · have hc := hmonImpl.coeff_natDegree
      rw [natDegreeEqCard_2] at hc
      rw [hc, Nat.sub_self, pow_zero, one_mul, mul_one]
      simp
    · intro i hi hNeInProof
      have hlt : i < s.card := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hNeInProof
      simp [Nat.sub_ne_zero_of_lt hlt]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have h := natDegreeIdentity_37             (∏ t ∈ s, (X + C (t : ℤ))) a hb
    rw [natDegreeEqCard_2] at               h
    have key : (rangeNatDegree (∏ t ∈ s, (X + C (t : ℤ))) a b : ℚ) = ((∏ t ∈ s, (a + t * b) : ℤ) : ℚ) := by
      rw [h, Polynomial.map_prod, eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      push_cast
      refine Finset.prod_congr rfl fun t _ => ?_
      simp
      field_simp
    exact_mod_cast key

end Corollaries
