import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

section
variable {d : ℕ} {V : Type}

private theorem genEqOrder (i : Fin d) : gen i * gen i = (1 : Order.DualNumberInProof d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem genIdentity_10 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.DualNumberInProof d) :=
  inv_eq_of_mul_eq_one_right (genEqOrder i)

private theorem wIdentity_49 [DecidableEq V] {e : Sym2 V} (he : e.IsDiag) (w : V) : matrixGeneralLinearGroup e w = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [TranspositionSystems.matrixGeneralLinearGroup]

private theorem uEqW_2 {e : Sym2 V} (he : e.IsDiag) {u w : V} (hu : u ∈ e) (hw : w ∈ e) :
    u = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    rw [Sym2.mem_iff, or_self] at hu hw
    rw [hu, hw]

private theorem unfoldSubgroupMem (S : Finset (Fin d)) : cardLeAdd S ∈ intermediateFieldGt S := by
  unfold cardLeAdd matrixNeNatAbs
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

variable [DecidableEq V] [Fintype V] (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem mulIdentity_445 (v : V) (g h : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε v (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem mulIdentity_382 (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem vIdentity_25 (v : V) : subalgebraMatrixInl ε v 1 = v := (hW d V ε v).2.1

private theorem oneIdentity_93 (v : V) : endInProof_2 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem genIdentity_29 (v : V) (i : Fin (d + 2)) : subalgebraMatrixInl ε v (gen i) = TranspositionSystems.matrixGeneralLinearGroup (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem genIdentity_34 (v : V) (i : Fin (d + 2)) :
    endInProof_2 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private theorem arithmeticEq_14 (v : V) (g : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε v (endInProof_2 ε v g) = subalgebraMatrixInl ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem hprodGroupEq (hS : ForAllDataIsDiagCondition) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, ClosedImpl ε T v) (w : V) {g g' : Order.DualNumberInProof (d + 2)} (hg : g ∈ intermediateFieldGt T) (hg' : g' ∈ intermediateFieldGt T)
    (h : subalgebraMatrixInl ε w g = subalgebraMatrixInl ε w g') : endInProof_2 ε w g = endInProof_2 ε w g' := by
  have hprodImpl : g' = g * (g⁻¹ * g') := by group
  have hend : subalgebraMatrixInl ε (subalgebraMatrixInl ε w g) (g⁻¹ * g') = subalgebraMatrixInl ε w g := by
    rw [← mulIdentity_445 hW, ← hprodImpl, h]
  have honeImpl := hS d V ε T (subalgebraMatrixInl ε w g) hε (hT _) (g⁻¹ * g') (mul_mem (inv_mem hg) hg') hend
  rw [hprodImpl, mulIdentity_382 hW, honeImpl, mul_one]

private theorem orderGt (hS : ForAllDataIsDiagCondition) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, ClosedImpl ε T v) (w : V) : ((fun g => endInProof_2 ε w g) '' (intermediateFieldGt T : Set (Order.DualNumberInProof (d + 2)))).Finite := by
  apply Set.Finite.of_finite_image (f := subalgebraMatrixInl ε w) (Set.toFinite _)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ h
  simp only [arithmeticEq_14 hW] at h
  exact hprodGroupEq hW ε hS hε hT w hg hg' h

end

theorem eraseUnfold : CMFieldPropertiesCondition_2 := by
  intro uniformMordellCountSharpEqRoot erase eraseInProof_5
  unfold ClosedRangeCondition ArithmeticGeneratorsCondition_14
  intro d D V _ _ j ε ε' fIdentity S hclosed hmonomial v
  have hW := uniformMordellCountSharpEqRoot.arithmeticCondition_4
  set T : Finset (Fin (d + 2)) := {i | j i ∈ S} with hTdef
  have hε : ∀ i, ¬(ε i).IsDiag := fun i => (fIdentity.1 i).2
  obtain ⟨π, σ, hgen, -, -, hAddIdentity_44⟩ := erase d D V j ε ε' fIdentity
  have ballInProof_13 : ∀ g ∈ intermediateFieldGt T, σ g ∈ intermediateFieldGt S := by
    intro g hg
    refine (Subgroup.closure_le ((intermediateFieldGt S).comap σ)).2 ?_ hg
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, hTdef] at hi
    simp only [SetLike.mem_coe, Subgroup.mem_comap, (hgen i).2]
    exact Subgroup.subset_closure ⟨j i, hi, rfl⟩
  let Inv : Order.DualNumberInProof (D + 2) → Prop := fun h =>
    (∃ g ∈ intermediateFieldGt T, subalgebraMatrixInl ε v g = subalgebraMatrixInl ε' v h ∧ endInProof_2 ε' v h = σ (endInProof_2 ε v g)) ∨
    ∃ p ∈ S, p ∉ Set.range j ∧ ∃ u ∈ ε' p, ∃ g ∈ intermediateFieldGt T, subalgebraMatrixInl ε v g = u ∧ ∃ g' ∈ intermediateFieldGt T,
      subalgebraMatrixInl ε u g' = subalgebraMatrixInl ε' v h ∧ endInProof_2 ε' v h = σ (endInProof_2 ε v g) * gen p * σ (endInProof_2 ε u g')
  have step : ∀ h, Inv h → ∀ i ∈ S, Inv (h * gen i) := by
    intro h hh i hi
    have hdm := mulIdentity_445 hW ε' v h (gen i)
    have hlm := mulIdentity_382 hW ε' v h (gen i)
    by_cases hr : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hr
      have hk : gen k ∈ intermediateFieldGt T := Subgroup.subset_closure ⟨k, by simpa [hTdef] using hi, rfl⟩
      have hd1Impl : subalgebraMatrixInl ε' (subalgebraMatrixInl ε' v h) (gen (j k)) = subalgebraMatrixInl ε (subalgebraMatrixInl ε' v h) (gen k) := by
        rw [← (hgen k).2]; exact ((hAddIdentity_44 _).2 _).1
      have hl1Impl : endInProof_2 ε' (subalgebraMatrixInl ε' v h) (gen (j k)) = σ (endInProof_2 ε (subalgebraMatrixInl ε' v h) (gen k)) := by
        rw [← (hgen k).2]; exact ((hAddIdentity_44 _).2 _).2
      rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g, hg, hgu, g', hg', hd, hx⟩
      · refine Or.inl ⟨g * gen k, mul_mem hg hk, ?_, ?_⟩
        · rw [mulIdentity_445 hW, hdm, hd1Impl, hd]
        · rw [hlm, hl1Impl, mulIdentity_382 hW, map_mul, hx, hd]
      · refine Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g' * gen k, mul_mem hg' hk, ?_, ?_⟩
        · rw [mulIdentity_445 hW, hdm, hd1Impl, hd]
        · rw [hlm, hl1Impl, mulIdentity_382 hW, map_mul, hx, hd]
          simp only [mul_assoc]
    · have hdiag := fIdentity.2 i hr
      have hd1Impl : subalgebraMatrixInl ε' (subalgebraMatrixInl ε' v h) (gen i) = subalgebraMatrixInl ε' v h := by
        rw [genIdentity_29 hW, wIdentity_49 hdiag]
      by_cases hm : subalgebraMatrixInl ε' v h ∈ ε' i
      · have hl1Impl : endInProof_2 ε' (subalgebraMatrixInl ε' v h) (gen i) = gen i := by simp [genIdentity_34 hW, hm]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g,           hg, hgu, g', hg', hd, hx⟩
        · refine Or.inr ⟨i, hi, hr, subalgebraMatrixInl ε' v h, hm, g, hg, hd,        1, one_mem _, ?_, ?_⟩
          · rw [vIdentity_25 hW, hdm, hd1Impl]
          · rw [hlm, hl1Impl, hx, oneIdentity_93 hW, map_one, mul_one]
        · have hpi : p = i := hmonomial p hp i hi hpr hr u hu (σ g')        (ballInProof_13 g' hg')
            (by rw [((hAddIdentity_44 u).2 g').1, hd]; exact hm)
          subst hpi
          have hud : u = subalgebraMatrixInl ε' v h := uEqW_2 hdiag                  hu hm
          have honeImpl : endInProof_2 ε u g' = 1 := eraseInProof_5 d V ε T u hε (hclosed u) g' hg' (by rw [hd, hud])
          refine Or.inl ⟨g, hg, ?_, ?_⟩
          · rw [hgu, hdm, hd1Impl, hud]
          · rw [hlm, hl1Impl, hx, honeImpl, map_one, mul_one, mul_assoc,   genEqOrder, mul_one]
      · have hl1Impl : endInProof_2 ε' (subalgebraMatrixInl ε' v h) (gen i) = 1 := by simp [genIdentity_34 hW, hm]
        have he : endInProof_2 ε' v (h * gen i) = endInProof_2 ε' v h := by rw  [hlm, hl1Impl, mul_one]
        have hd' : subalgebraMatrixInl ε' v (h * gen i) = subalgebraMatrixInl ε' v h := by    rw [hdm, hd1Impl]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu,          g, hg, hgu, g', hg', hd, hx⟩
        · exact Or.inl ⟨g, hg, by rw [hd', hd], by rw [he,            hx]⟩
        · exact Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g',            hg', by rw [hd', hd], by rw [he, hx]⟩
  have hinv : ∀ h ∈ intermediateFieldGt S, Inv h := by
    intro h hh
    refine Subgroup.closure_induction_right (p := fun h _ => Inv h) ?_ ?_ ?_ hh
    · exact Or.inl ⟨1, one_mem _, by rw [vIdentity_25 hW, vIdentity_25 hW],
        by rw [oneIdentity_93 hW, oneIdentity_93 hW, map_one]⟩
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      exact step x hx i hi
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      rw [genIdentity_10]
      exact step x hx i hi
  have hF : (σ '' ((fun g => endInProof_2 ε v g) '' (intermediateFieldGt T : Set (Order.DualNumberInProof (d + 2)))) ∪
      ⋃ p : Fin (D + 2), ⋃ u : V, Set.image2 (fun a b => σ a * gen p * σ b)
        ((fun g => endInProof_2 ε v g) '' (intermediateFieldGt T : Set (Order.DualNumberInProof (d + 2))))
        ((fun g => endInProof_2 ε u g) '' (intermediateFieldGt T : Set (Order.DualNumberInProof (d + 2))))).Finite :=
    ((orderGt hW ε eraseInProof_5 hε hclosed v).image σ).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun u =>
        (orderGt hW ε eraseInProof_5 hε hclosed v).image2 _ (orderGt hW ε eraseInProof_5 hε hclosed u))
  by_contra hnc
  refine Set.infinite_range_of_injective ((uniformMordellCountSharpEqRoot.chain D V ε' S v).1 hnc).1 (hF.subset ?_)
  rintro _ ⟨n, rfl⟩
  rcases hinv _ (zpow_mem (unfoldSubgroupMem S) n) with
    ⟨g, hg, -, hx⟩ | ⟨p, -, -, u, -, g, hg, rfl, g', hg', -, hx⟩
  · exact Or.inl ⟨_, ⟨g, hg, rfl⟩, hx.symm⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨subalgebraMatrixInl ε v g,
      ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, hx.symm⟩⟩⟩)

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
