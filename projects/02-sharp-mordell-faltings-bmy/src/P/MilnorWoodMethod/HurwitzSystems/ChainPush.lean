import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof

private lemma genEqOrder {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.DualNumberInProof d) :=
  (map_mul (PresentedGroup.mk _) _ _).symm.trans (PresentedGroup.one_of_mem ⟨i, rfl⟩)

private lemma unfoldSubgroupMem {d : ℕ} (S : Finset (Fin d)) : cardLeAdd S ∈ intermediateFieldGt S := by
  unfold cardLeAdd matrixNeNatAbs
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

theorem chainPush : CMFieldPropertiesCondition_5 := by
  intro ihxInProof_4 d V _ _ ε S v hnc
  classical
  have hW := ihxInProof_4.arithmeticCondition_4
  have hC := ihxInProof_4.chain
  by_contra hno
  have hallImpl : ∀ g ∈ intermediateFieldGt S, ∃ n : ℤ, endInProof_2 ε v g = endInProof_2 ε v (cardLeAdd S ^ n) := by
    intro g hg
    by_contra h
    push Not at h
    exact hno ⟨g, hg, h⟩
  have hinj := ((hC d V ε S v).1 hnc).1
  have hmul : ∀ w g h, subalgebraMatrixInl ε w (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε w g) h ∧
      endInProof_2 ε w (g * h) = endInProof_2 ε w g * endInProof_2 ε (subalgebraMatrixInl ε w g) h := fun w g h => ((hW d V ε w).2.2.2.2 g).1 h
  have honeImpl : ∀ w, subalgebraMatrixInl ε w 1 = w := fun w => (hW d V ε w).2.1
  have hVIdentity : ∀ w g g', endInProof_2 ε w g = endInProof_2 ε w g' → subalgebraMatrixInl ε w g = subalgebraMatrixInl ε w g' := by
    intro w g g' h
    rw [← ((hW d V ε w).2.2.2.2 g).2.1, h, ((hW d V ε w).2.2.2.2 g').2.1]
  have hCombIdentity : ∀ w g h (m k : ℤ), endInProof_2 ε w g = endInProof_2 ε w (cardLeAdd S ^ m) →
      endInProof_2 ε (subalgebraMatrixInl ε w g) h = endInProof_2 ε (subalgebraMatrixInl ε w g) (cardLeAdd S ^ k) →
      endInProof_2 ε w (g * h) = endInProof_2 ε w (cardLeAdd S ^ (m + k)) := by
    intro w g h m k hg hh
    rw [(hmul w g h).2, hg, hh, hVIdentity w g _ hg, zpow_add, (hmul w _ _).2]
  let O : Finset V := Finset.univ.filter fun w => ∃ a : ℤ, subalgebraMatrixInl ε v (cardLeAdd S ^ a) = w
  have hex : ∀ w ∈ O, ∀ g ∈ intermediateFieldGt S, ∃ m : ℤ, endInProof_2 ε w g = endInProof_2 ε w (cardLeAdd S ^ m) := by
    intro w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨b, hb⟩ := hallImpl (cardLeAdd S ^ a * g) (mul_mem (zpow_mem (unfoldSubgroupMem S) a) hg)
    refine ⟨b - a, ?_⟩
    have h2 : cardLeAdd S ^ b = cardLeAdd S ^ a * cardLeAdd S ^ (b - a) := by
      rw [← zpow_add, add_sub_cancel]
    rw [(hmul v _ _).2, h2, (hmul v _ _).2] at hb
    exact mul_left_cancel hb
  have huniq : ∀ w ∈ O, ∀ m k : ℤ, endInProof_2 ε w (cardLeAdd S ^ m) = endInProof_2 ε w (cardLeAdd S ^ k) → m = k := by
    intro w hw m k h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    have h2 : endInProof_2 ε v (cardLeAdd S ^ (a + m)) = endInProof_2 ε v (cardLeAdd S ^ (a + k)) := by
      rw [zpow_add, zpow_add, (hmul v _ _).2, (hmul v _ _).2, h]
    have h3 : a + m = a + k := hinj h2
    omega
  have hO : ∀ w ∈ O, ∀ g ∈ intermediateFieldGt S, subalgebraMatrixInl ε w g ∈ O := by
    intro w hw g hg
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a + m, ?_⟩
    rw [hVIdentity _ g _ hm, zpow_add, (hmul v _ _).1]
  let κ : V → Order.DualNumberInProof (d + 2) → ℤ := fun w g =>
    Classical.epsilon fun m : ℤ => endInProof_2 ε w g = endInProof_2 ε w (cardLeAdd S ^ m)
  have hκ : ∀ w ∈ O, ∀ g (m : ℤ), endInProof_2 ε w g = endInProof_2 ε w (cardLeAdd S ^ m) → κ w g = m := by
    intro w hw g m hm
    exact huniq w hw _ _ ((Classical.epsilon_spec (p := fun m : ℤ => endInProof_2 ε w g = endInProof_2 ε w (cardLeAdd S ^ m))
      ⟨m, hm⟩).symm.trans hm)
  have haddImpl : ∀ w ∈ O, ∀ g ∈ intermediateFieldGt S, ∀ h ∈ intermediateFieldGt S, κ w (g * h) = κ w g + κ (subalgebraMatrixInl ε w g) h := by
    intro w hw g hg h hh
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨k, hk⟩ := hex _ (hO w hw g hg) h hh
    rw [hκ w hw g m hm, hκ _ (hO w hw g hg) h k hk]
    exact hκ w hw _ _ (hCombIdentity w g h m k hm hk)
  let F : Order.DualNumberInProof (d + 2) → ℤ := fun g => ∑ w ∈ O, κ w g
  have hMulEqAdd_10 : ∀ g ∈ intermediateFieldGt S, ∀ h ∈ intermediateFieldGt S, F (g * h) = F g + F h := by
    intro g hg h hh
    simp only [F]
    rw [Finset.sum_congr rfl fun w hw => haddImpl w hw g hg h hh, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_nbij' (fun w => subalgebraMatrixInl ε w g) (fun u => subalgebraMatrixInl ε u g⁻¹) (fun w hw => hO w hw g hg)
      (fun u hu => hO u hu g⁻¹ (inv_mem hg))
      (fun w _ => by rw [← (hmul w g g⁻¹).1, mul_inv_cancel, honeImpl])
      (fun u _ => by rw [← (hmul u g⁻¹ g).1, inv_mul_cancel, honeImpl]) (fun w _ => rfl)
  have hF1Impl : F 1 = 0 :=
    Finset.sum_eq_zero fun w hw => hκ w hw 1 0 (by rw [zpow_zero])
  have hF : ∀ g ∈ intermediateFieldGt S, F g = 0 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hgi : gen i ∈ intermediateFieldGt S := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have h2 := hMulEqAdd_10 _ hgi _ hgi
      rw [genEqOrder, hF1Impl] at h2
      omega
    | one => exact hF1Impl
    | mul x y hx hy ihx ihy => rw [hMulEqAdd_10 x hx y hy, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have h2 := hMulEqAdd_10 _ (inv_mem hx) _ hx
      rw [inv_mul_cancel, hF1Impl, ihx] at h2
      omega
  have hFc : F (cardLeAdd S) = O.card := by
    simp only [F]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [hκ w hw _ 1 (by rw [zpow_one])]; simp
  have hvImpl : v ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by rw [zpow_zero, honeImpl]⟩
  have hpos := Finset.card_pos.2 ⟨v, hvImpl⟩
  rw [hF _ (unfoldSubgroupMem S)] at hFc
  omega

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
