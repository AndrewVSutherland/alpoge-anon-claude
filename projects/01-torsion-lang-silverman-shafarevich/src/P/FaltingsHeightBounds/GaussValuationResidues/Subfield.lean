module
public import P.FaltingsHeightBounds.GaussValuationExtensions.DerivationHuHcardCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.UpdateCondition
open Polynomial

namespace PrimeCharPCondition_121

variable {κ : Type} [Field κ]

def subfieldInProof_125 (D : Derivation ℤ κ κ) : Subfield κ where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by simp_all [Set.mem_setOf_eq, Derivation.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all [Set.mem_setOf_eq]
  zero_mem' := D.map_zero
  neg_mem' {a} ha := by simp_all [Set.mem_setOf_eq]
  inv_mem' x hx := by simp_all [Set.mem_setOf_eq, Derivation.leibniz_inv]

theorem mvPolynomialIdentity_9 (D : Derivation ℤ κ κ) (K : Subfield κ) (hK : ∀ a ∈ K, D a = 0) (z : κ) (q : K[X]) :
    D (aeval z q) = aeval z (derivative q) * D z := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, hq, hr, add_mul]
  | monomial n a =>
    have ha : D (algebraMap K κ a) = 0 := hK _ a.2
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, ha, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

end PrimeCharPCondition_121

open PrimeCharPCondition_121 in
public theorem submoduleRange : PrimeCharPCondition_121 := by
  intro κ _ p _ _ g t D hD hgen x hx
  set submoduleInProof_12 : Set κ := Set.range fun y : κ => y ^ p
  have hp : p.Prime := Fact.out
  have hSubmoduleIdentity_137 : ∀ j, ∀ z ∈ submoduleInProof_12, D j z = 0 := by
    rintro j _ ⟨y, rfl⟩
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have key : ∀ s : Finset (Fin g), ∀ z ∈ Subfield.closure (submoduleInProof_12 ∪ t '' s), (∀ k ∈ s, D k z = 0) →
      ∃ y, y ^ p = z := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro z hz _
      simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at hz
      have hle : Subfield.closure submoduleInProof_12 ≤ (frobenius κ p).fieldRange :=
        Subfield.closure_le.2 (by rintro _ ⟨y, rfl⟩; exact ⟨y, by rw [frobenius_def]⟩)
      obtain ⟨y, hy⟩ := hle hz
      exact ⟨y, by rw [← hy, frobenius_def]⟩
    · intro j s hj ih z hz hzkImpl
      set K := Subfield.closure (submoduleInProof_12 ∪ t '' s)
      have hSubfield_3 : ∀ a ∈ K, D j a = 0 := by
        have hle : K ≤ subfieldInProof_125 (D j) := Subfield.closure_le.2 (by
          rintro _ (h | ⟨k, hk, rfl⟩)
          · exact hSubmoduleIdentity_137 j _ h
          · show D j (t k) = 0
            rw [hD, if_neg (by rintro rfl; exact hj (Finset.mem_coe.1 hk))])
        exact fun a ha => hle ha
      have htKImpl : t j ∉ K := fun h => by simpa [hD] using hSubfield_3 _ h
      have hPowEqSubfield : t j ^ p ∈ K := Subfield.subset_closure (Or.inl ⟨t j, rfl⟩)
      set a : K := ⟨t j ^ p, hPowEqSubfield⟩
      have hirr : Irreducible (X ^ p - C a : K[X]) := X_pow_sub_C_irreducible_of_prime hp fun b hb => htKImpl (by
        have hb' : (b : κ) ^ p = t j ^ p := by simpa [a] using congrArg Subtype.val hb
        have h0 : ((b : κ) - t j) ^ p = 0 := by rw [sub_pow_char, hb', sub_self]
        rw [← sub_eq_zero.1 ((pow_eq_zero_iff hp.ne_zero).1 h0)]
        exact b.2)
      have hmonImpl : (X ^ p - C a : K[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
      have oneLeExpExp : aeval (t j) (X ^ p - C a : K[X]) = 0 := by
        rw [map_sub, map_pow, aeval_X, aeval_C]
        exact sub_self _
      have hminImpl : X ^ p - C a = minpoly K (t j) := minpoly.eq_of_irreducible_of_monic hirr oneLeExpExp hmonImpl
      have hint : IsIntegral K (t j) := ⟨_, hmonImpl, by rwa [← aeval_def]⟩
      have hdegImpl : (minpoly K (t j)).natDegree = p := by rw [← hminImpl, natDegree_X_pow_sub_C]
      have hIntermediateFieldMembership : z ∈ IntermediateField.adjoin K {t j} := by
        have hle : Subfield.closure (submoduleInProof_12 ∪ t '' ↑(insert j s)) ≤ (IntermediateField.adjoin K {t j}).toSubfield :=
          Subfield.closure_le.2 (by
            rintro _ (h | ⟨k, hk, rfl⟩)
            · exact IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Or.inl h)⟩ : K)
            · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hk) with rfl | hk
              · exact IntermediateField.mem_adjoin_simple_self K _
              · exact IntermediateField.algebraMap_mem _
                  (⟨_, Subfield.subset_closure (Or.inr ⟨k, Finset.mem_coe.2 hk, rfl⟩)⟩ : K))
        exact hle hz
      obtain ⟨f, hfdegImpl, hf⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval ⟨z, hIntermediateFieldMembership⟩
      have hzf : z = aeval (t j) f := by
        have := congrArg Subtype.val hf
        simpa [IntermediateField.AdjoinSimple.coe_aeval_gen_apply] using this
      rw [IntermediateField.adjoin.powerBasis_dim, hdegImpl] at hfdegImpl
      have hderImpl : aeval (t j) (derivative f) = 0 := by
        have := hzkImpl j (Finset.mem_insert_self j s)
        rwa [hzf, mvPolynomialIdentity_9 (D j) K hSubfield_3, hD, if_pos rfl, mul_one] at this
      have hPolynomialDistinct_5 : derivative f = 0 := by
        by_contra hNeInProof
        have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K (t j) hNeInProof hderImpl)
        have h2 := natDegree_derivative_le f
        rw [hdegImpl] at h1
        omega
      have hcoeff : ∀ N, 0 < N → f.coeff N = 0 := by
        intro N hN
        by_cases hNLeP : N < p
        · have h1 : (derivative f).coeff (N - 1) = 0 := by rw [hPolynomialDistinct_5, coeff_zero]
          rw [coeff_derivative, Nat.sub_add_cancel hN] at h1
          have hN' : ((N - 1 : ℕ) : K) + 1 = (N : K) := by rw [Nat.cast_pred hN, sub_add_cancel]
          rw [hN'] at h1
          rcases mul_eq_zero.1 h1 with h | h
          · exact h
          · exfalso
            have hk : (N : κ) = 0 := by rw [← map_natCast (algebraMap K κ) N, h, map_zero]
            exact hNLeP.not_ge (Nat.le_of_dvd hN ((CharP.cast_eq_zero_iff κ p N).1 hk))
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hfC : f = C (f.coeff 0) :=
        eq_C_of_natDegree_le_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN => hcoeff N hN)
      have hAdjoinMembership_2 : z ∈ K := by
        rw [hzf, hfC, aeval_C]
        exact (f.coeff 0).2
      exact ih z hAdjoinMembership_2 fun k hk => hzkImpl k (Finset.mem_insert_of_mem hk)
  have hxtop : x ∈ Subfield.closure (submoduleInProof_12 ∪ t '' ↑(Finset.univ : Finset (Fin g))) := by
    rw [Finset.coe_univ, Set.image_univ, hgen]
    exact Subfield.mem_top x
  exact key Finset.univ x hxtop fun k _ => hx k

end Arithmetic.AbelianHeights.Dual.UpdateCondition
