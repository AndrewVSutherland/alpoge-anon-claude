import P.ArithmeticMiyaokaYau.SlopeInequalities.WBound

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem valCondition_18 : ValCondition_16 := by
  intro T hR hF hG hM F K _ _ _ _ _ _ n C X s N g ν b l W e v₀ t κ hP hg h2 hW hAddIdentity_15 hl hc he hvImpl ht hκ hvl hn
  obtain ⟨G, submonoidInProof, G2⟩ := hG F K n C X s N g ν b l W hP hg h2 hW hl hc
  have a₀ : HermiteCondition v₀ l := ⟨hvImpl, t, ht, hvl⟩
  obtain ⟨β₀, hβ₀⟩ := T.valuationInProof_4 AlgebraicClosureCarrier v₀ (oneBound_29 hvImpl)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → CondSuccCondition v₀ X b w f δ →
      CondSuccCondition v₀ X b w f' δ' → (∀ j, C.RationalPointInProof F (f j)) → (∀ j, C.RationalPointInProof F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 n2Impl r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1
        (show f' i ∈ Submodule.span AlgebraicClosureCarrier (.range f) by rw [n1.1, ← n2Impl.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have b1Impl := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have b2Impl := (n2Impl.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → AlgebraicClosureCarrier) j • f' j = f' i by simp [Pi.single_apply]] at b2Impl
      rw [ha] at b1Impl
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← hvl, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact b1Impl.trans (mul_le_mul_of_nonneg_left (b2Impl.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (oneBound_118 v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have realInProof_41 : ∀ w ∈ W, CondSuccCondition v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).isOpenMemTarget w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (realInProof_41 w hw) (he w hw) (submonoidInProof w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c hc => ?_⟩
  have good : ∀ v β, HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β → ValuationCondition β X b W (valuationStrictBound e c) ν := fun v β hvImpl hβ => by
    refine hM K X s b hP.branch β W g ν G _ hAddIdentity_15 (G2 v β hvImpl hβ) fun w hw => ?_
    obtain ⟨c', b1Impl, b2Impl⟩ := co w hw _ _ 0 _ (zero_add _) (realInProof_41 w hw) (hn w hw) (submonoidInProof w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => β.map_sum_lt one_ne_zero fun j _ => ?_,
      fun i => ?_⟩
    · rw [← NNReal.coe_lt_one]
      change logHeightLeFinrank_2 β _ < 1
      rw [← hβ, hvImpl.valuationLtOne_8, map_mul]
      refine (mul_le_mul_of_nonneg_left (b1Impl j k) (apply_nonneg _ _)).trans_lt ?_
      rw [← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
      exact hc w hw i j
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← b2Impl]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  refine ⟨fun w hw h => ?_, good⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F AlgebraicClosureCarrier)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).isOpenMemTarget w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end Arithmetic.Parshin.PluricanonicalDegree
