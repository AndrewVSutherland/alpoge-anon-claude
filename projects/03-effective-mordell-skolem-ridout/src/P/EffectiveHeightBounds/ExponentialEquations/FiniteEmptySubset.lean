module

public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace
open NumberField

private lemma eraseIdentity_10 {K : Type} [AddCommMonoid K] {r : ℕ} (I : Finset (Fin r))
    (j₀ : Fin r) (g : Fin r → K) :
    ∑ i, g ((I.erase j₀).equivFin.symm i) = ∑ j ∈ I.erase j₀, g j := by
  rw [Equiv.sum_comp (I.erase j₀).equivFin.symm (fun s => g s)]
  exact Finset.sum_coe_sort _ g

theorem finiteEmptySubset : ComputableConditionCondition_5 := by
  intro valueInProof_6 summandInProof_5 K _ _ T r a I j₀ hMulLeAdd
  classical
  by_cases ha : a j₀ = 0
  · refine Set.finite_empty.subset ?_
    rintro x ⟨-, -, -, hminImpl⟩
    exact hminImpl.2.1 j₀ hMulLeAdd (by simp [ha])
  let e : Fin (I.erase j₀).card ≃ {j // j ∈ I.erase j₀} := (I.erase j₀).equivFin.symm
  let a' : Fin (I.erase j₀).card → K := fun i => -a (e i) / a j₀
  obtain ⟨A, hA⟩ := valueInProof_6 (I.erase j₀).card (Module.finrank ℚ K)
  let C : ℝ := A * (1 + formHeight a' + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T))
  let f : (Fin r → K) → (Fin (I.erase j₀).card → K) := fun x i => x (e i)
  have hmemI : ∀ i, ((e i : {j // j ∈ I.erase j₀}) : Fin r) ∈ I :=
    fun i => Finset.mem_of_mem_erase (e i).2
  refine Set.Finite.of_finite_image (f := f) ((summandInProof_5 K _ C).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx0, -, hxu, hminImpl⟩, rfl⟩
    have coeffInProof_52 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
      have h := hminImpl.2.2.1
      simp only at h
      rw [← Finset.add_sum_erase I _ hMulLeAdd, hx0, mul_one] at h
      linear_combination h
    have evalEqNatDegree : ∀ J : Finset (Fin (I.erase j₀).card),
        ∑ i ∈ J, a' i * f x i = -(a j₀)⁻¹ * ∑ i ∈ J, a (e i) * x (e i) := by
      intro J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a', f]
      ring
    refine hA K rfl T a' (f x) (fun i => hxu _ (hmemI i)) ?_ ?_
    · rw [evalEqNatDegree,
        eraseIdentity_10 I j₀ (fun j => a j * x j), coeffInProof_52, neg_mul_neg, inv_mul_cancel₀ ha]
    · intro J hJImpl h
      let emb : Fin (I.erase j₀).card ↪ Fin r :=
        e.toEmbedding.trans (Function.Embedding.subtype _)
      have hJsubImpl : J.map emb ⊂ I := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨j₀, hMulLeAdd, ?_⟩
        · intro j hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
          exact hmemI i
        · intro hj
          obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hj
          exact Finset.ne_of_mem_erase (e i).2 hi
      have hNeInProof := hminImpl.2.2.2 _ hJsubImpl (hJImpl.map)
      rw [Finset.sum_map] at hNeInProof
      rw [evalEqNatDegree] at h
      exact hNeInProof ((mul_eq_zero.1 h).resolve_left (by simpa using ha))
  · rintro x ⟨hx0, hx1, -, -⟩ y ⟨hy0, hy1, -, -⟩ hxy
    funext j
    by_cases hCardLeCardIdentity : j ∈ I
    · by_cases hj : j = j₀
      · rw [hj, hx0, hy0]
      · have hm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hj, hCardLeCardIdentity⟩
        have := congrFun hxy (e.symm ⟨j, hm⟩)
        simpa [f] using this
    · rw [hx1 j hCardLeCardIdentity, hy1 j hCardLeCardIdentity]

end Arithmetic.Roth.Subspace
