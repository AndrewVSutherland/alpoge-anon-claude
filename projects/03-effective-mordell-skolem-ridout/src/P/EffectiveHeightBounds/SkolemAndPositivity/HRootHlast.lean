module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

theorem hRootHlast : ArithmeticRothCondition_47 := by
  classical
  intro arithmeticLevelSeven_35 hB hRoot hI K _ _ N M c u0 hlast hc hu hcard
  set g := (revInProof_2 (N + 1) c).map (Int.castRingHom K) with hg
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hcard; simp at hcard
  have logHeightLeFinrank : ∀ x : K, aeval x (revInProof_2 (N + 1) c) = g.eval x := fun x =>
    (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → K := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have hRootsEqMultiset : ∀ s, aeval (α s) (revInProof_2 (N + 1) c) = 0 := fun s => by
    rw [logHeightLeFinrank]; exact ((mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2))
  have hNeInProof : ∀ s, α s ≠ 0 := fun s h => by
    have := hRootsEqMultiset s
    rw [h, revInProof_2] at this
    simp only [map_sub, map_pow, aeval_X, map_sum, Fin.sum_univ_castSucc,
      Fin.rev_last, Fin.rev_castSucc, Fin.val_succ] at this
    simp at this
    exact hlast this
  have hLogEqBy_14 := fun s => hRoot K (N + 1) M c hc _ (hRootsEqMultiset s)
  let m : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hm : ∑ s, m s = N + 1 := by
    rw [← hcard, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : K))
  have hmle : ∀ s, m s ≤ N + 1 := fun s =>
    hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  obtain ⟨D, P, hD, hDb, hNatDegreeLeN, hPc, hPe⟩ := hI K (N + 1) M _ α m u0 hinj hNeInProof hLogEqBy_14 hm hu
  refine ⟨_, α, D, P, hcard ▸ Multiset.toFinset_card_le _, hinj, hNeInProof, hLogEqBy_14, ?_, hD, hDb, ?_, hPc, ?_⟩
  · intro x hx
    rw [logHeightLeFinrank] at hx
    exact ⟨e.symm ⟨x, Multiset.mem_toFinset.2 ((mem_roots hg0).2 hx)⟩, by simp [α]⟩
  · intro i
    by_cases h : P i = 0
    · simp [h]
    · exact ((natDegree_lt_iff_degree_lt h).2 (hNatDegreeLeN i)).trans_le (hmle i)
  · have h1 : RevCondition (N + 1) c fun k => D * (recSeq (N + 1) c u0 k : K) := by
      intro k
      simp only
      rw [(hB.1 (N + 1) c u0).2 k]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    have hexpImpl : ∀ k : ℕ, expPolySum α P k =
        ∑ s, ∑ j ∈ Finset.range (m s), (P s).coeff j * ((k : K) ^ j * α s ^ k) := by
      intro k
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : P s = 0
      · simp [h]
      · rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).2 (hNatDegreeLeN s)), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : RevCondition (N + 1) c (expPolySum α P) := by
      intro k
      simp only [hexpImpl, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := arithmeticLevelSeven_35 K (N + 1) c (α s) (m s) (hNeInProof s)
        (by simp only [m]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
        (Finset.mem_range.1 hj) k
      simp only at this
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have := hB.2 K (N + 1) c _ _ h1 h2 (fun k hk => by
      have := (hB.1 (N + 1) c u0).1 ⟨k, hk⟩
      simp only at this
      simp only [this]
      exact hPe ⟨k, hk⟩)
    exact fun k => congrFun this k

end Arithmetic.Roth.Subspace
