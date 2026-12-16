module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegralCondition

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic.V AbcStatement Corollaries.Curves

theorem encardBound_4 {F : Type} [Field F] (a b : F) :
    {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}.encard ≤ 5 := by
  classical
  set q : F[X] := X ^ 2 - C b with hq
  set c : F[X] := X ^ 3 + C a * X + C b with hc
  have hq0Impl : q ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) b
  have hc0 : c ≠ 0 := by
    intro h
    have h3 := congrArg (fun r => coeff r 3) h
    simp [hc] at h3
  have hsub : {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} ⊆
      (fun y => ((0 : F), y)) '' (q.roots.toFinset : Set F) ∪
        (fun x => (x, (0 : F))) '' (c.roots.toFinset : Set F) := by
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    rcases mul_eq_zero.1 h2 with hx | hy
    · subst hx
      refine Or.inl ⟨y, ?_, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq0Impl, IsRoot.def, hq]
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      simp only at h1
      rw [h1]; ring
    · subst hy
      refine Or.inr ⟨x, ?_, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hc0, IsRoot.def, hc]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      simp only at h1
      rw [← h1]; ring
  have hNatDegreeStrictBound : q.roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' q).trans (by rw [hq]; compute_degree))
  have hcd : c.roots.toFinset.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' c).trans (by rw [hc]; compute_degree))
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (2 : ℕ∞) + 3 := by
      gcongr
      · refine (Set.encard_image_le _ _).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast hNatDegreeStrictBound
      · refine (Set.encard_image_le _ _).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast hcd
    _ = 5 := by norm_num

theorem injectiveMemMonotone {α : Type} (f : α → ℝ) (s : Finset α) :
    ∃ P : Fin s.card → α, Function.Injective P ∧ (∀ i, P i ∈ s) ∧ Monotone (f ∘ P) := by
  classical
  let e : Fin s.card ≃ s := s.equivFin.symm
  let g : Fin s.card → ℝ := fun i => f (e i)
  refine ⟨fun i => (e (Tuple.sort g i) : α), ?_, fun i => (e _).2, Tuple.monotone_sort g⟩
  intro i j h
  exact (Tuple.sort g).injective (e.injective (Subtype.ext h))

end Corollaries.Integral
