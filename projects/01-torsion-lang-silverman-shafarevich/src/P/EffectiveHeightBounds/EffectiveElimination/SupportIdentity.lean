module
public import P.EffectiveHeightBounds.EffectiveElimination.Equations

@[expose] public section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private noncomputable def supportToList_4 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : othersInProof_2 :=
  f.support.toList.map fun m => (List.ofFn fun i : Fin n => m i, f.coeff m)

private theorem ofFnIdentity_5 {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) :
    (List.ofFn fun j : Fin n => m j).getD i 0 = m i := by
  simp

private theorem aevalIdentityEqF_3 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    (supportToList_4 f).aevalIdentity_20 n = f := by
  unfold supportToList_4 othersInProof_2.aevalIdentity_20
  rw [List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, ofFnIdentity_5, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : MvPolynomial (Fin n) ℤ))]

private theorem supportIdentity_57 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    ∀ t ∈ supportToList_4 f, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
  exact ⟨m, Finset.mem_toList.1 hm, ofFnIdentity_5 m⟩

private theorem idealEqFoldr (hcompleteInProof : AevalIdentityCondition_4) {n : ℕ} :
    ∀ (l : List othersInProof_2) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (othersInProof_2.aevalIdentity_20 n)) →
      ∃ cs : List othersInProof_2, cs.length = l.length ∧ (othersInProof_2.foldrInProof (cs.zip l)).aevalIdentity_20 n = f
  | [], f, hf => by
    have rEqZero : f = 0 := by simpa [Ideal.ofList] using hf
    exact ⟨[], rfl, by simp [rEqZero, othersInProof_2.foldrInProof, othersInProof_2.aevalIdentity_20]⟩
  | a :: l, f, hf => by
    have hsetImpl : {x | x ∈ (a :: l).map (othersInProof_2.aevalIdentity_20 n)} =
        insert (a.aevalIdentity_20 n) {x | x ∈ l.map (othersInProof_2.aevalIdentity_20 n)} := by
      ext x
      simp
    rw [Ideal.ofList, hsetImpl, Ideal.mem_span_insert] at hf
    obtain ⟨b, z, hz, rfl⟩ := hf
    obtain ⟨cs, hlen, hcs⟩ := idealEqFoldr hcompleteInProof l z hz
    refine ⟨supportToList_4 b :: cs, by simp [hlen], ?_⟩
    have hsum := hcompleteInProof.2.2.2.2.2.2.2.2.2.1 n
    rw [hsum, List.zip_cons_cons, List.map_cons, List.sum_cons, ← hsum, hcs,
      aevalIdentityEqF_3]

theorem supportIdentity_19 : MvPolynomialAevalIdentityCondition := fun hcompleteInProof =>
  ⟨fun _ f => ⟨supportToList_4 f, aevalIdentityEqF_3 f, supportIdentity_57 f⟩,
    fun _ l f hf => idealEqFoldr hcompleteInProof l f hf⟩

end Arithmetic.AbelianHeights
