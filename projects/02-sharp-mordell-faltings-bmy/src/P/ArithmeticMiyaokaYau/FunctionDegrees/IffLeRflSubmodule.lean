import P.ArithmeticMiyaokaYau.FunctionDegrees.OrderIdentity

noncomputable section
namespace Arithmetic.EffectiveFormImpl.MaxDefZifyTheory
open FunctionFieldCurves
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)
include L

theorem algebraMapEqZero_20 (c : k) : toNatInProof k (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, toNatEqZero]
  · have hf : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
    have h := toNatEqMax L hf ∅ (fun P hP => absurd (L.ratFunc k K P c hc) hP)
    rw [Finset.sum_empty] at h
    exact_mod_cast h

theorem addBound_443 (f g : K) : toNatInProof k (f + g) ≤ toNatInProof k f + toNatInProof k g := by
  by_cases hf : f = 0
  · simp [hf, toNatEqZero]
  by_cases hg : g = 0
  · simp [hg, toNatEqZero]
  by_cases hfg : f + g = 0
  · rw [hfg, toNatEqZero]; exact Nat.zero_le _
  let s := (FunctionFieldCurves.evalLePow k f).support ∪ (FunctionFieldCurves.evalLePow k g).support ∪
    (FunctionFieldCurves.evalLePow k (f + g)).support
  have hs1 : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (primeFactorsIff L hf h))
  have hs2Impl : ∀ P : PlaceImpl k K, P.valuationIdentity g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (primeFactorsIff L hg h))
  have hEquivIdentity : ∀ P : PlaceImpl k K, P.valuationIdentity (f + g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (primeFactorsIff L hfg h)
  zify
  rw [toNatEqMax L hfg s hEquivIdentity, toNatEqMax L hf s hs1, toNatEqMax L hg s hs2Impl, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have h := L.addValuationWithTop k K P (min (P.valuationIdentity f) (P.valuationIdentity g)) f g (Or.inr (min_le_left _ _))
    (Or.inr (min_le_right _ _))
  rcases h with h | h
  · exact absurd h hfg
  simp only [max_def, min_def] at h ⊢; split_ifs at h ⊢ <;> omega

theorem mulLeAdd_19 (f g : K) : toNatInProof k (f * g) ≤ toNatInProof k f + toNatInProof k g := by
  by_cases hf : f = 0
  · simp [hf, toNatEqZero]
  by_cases hg : g = 0
  · simp [hg, toNatEqZero]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  let s := (FunctionFieldCurves.evalLePow k f).support ∪ (FunctionFieldCurves.evalLePow k g).support ∪
    (FunctionFieldCurves.evalLePow k (f * g)).support
  have hs1 : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (primeFactorsIff L hf h))
  have hs2Impl : ∀ P : PlaceImpl k K, P.valuationIdentity g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (primeFactorsIff L hg h))
  have hEquivIdentity : ∀ P : PlaceImpl k K, P.valuationIdentity (f * g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (primeFactorsIff L hfg h)
  zify
  rw [toNatEqMax L hfg s hEquivIdentity, toNatEqMax L hf s hs1, toNatEqMax L hg s hs2Impl, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [L.unfoldVAdd k K P f g hf hg]
  simp only [max_def]; split_ifs <;> omega

theorem invZeroSupportEq (f : K) : toNatInProof k f⁻¹ = toNatInProof k f := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]
  let s := (FunctionFieldCurves.evalLePow k f).support
  have hs : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s := fun P h => primeFactorsIff L hf h
  have hs' : ∀ P : PlaceImpl k K, P.valuationIdentity f⁻¹ ≠ 0 → P ∈ s := fun P h =>
    hs P (by rw [orderIdentity L hf] at h; omega)
  zify
  rw [toNatEqMax L (inv_ne_zero hf) s hs', toNatEqMax L hf s hs, ← maxIdentity_47 L hf s hs]
  exact Finset.sum_congr rfl fun P _ => by rw [orderIdentity L hf, neg_neg]

theorem finrankIdentity_39 (f : K) (hc : ∀ c, f ≠ algebraMap k K c) :
    toNatInProof k f = Module.finrank (IntermediateField.adjoin k {f}) K ∧ 0 < toNatInProof k f := by
  obtain ⟨hfin, h⟩ := L.sumMax k K f hc
  have he : toNatInProof k f = Module.finrank (IntermediateField.adjoin k {f}) K := by
    unfold toNatInProof; rw [h]; simp
  refine ⟨he, ?_⟩
  rw [he]
  exact Module.finrank_pos

theorem placeBound_2 (f : K) (hf : f ≠ 0) : {P : PlaceImpl k K | P.oneLeFinrank 1 f}.Finite ∧
    {P : PlaceImpl k K | P.oneLeFinrank 1 f}.ncard ≤ toNatInProof k f ∧ {P : PlaceImpl k K | ¬P.oneLeFinrank 0 f}.Finite ∧
    {P : PlaceImpl k K | ¬P.oneLeFinrank 0 f}.ncard ≤ toNatInProof k f := by
  let s := (FunctionFieldCurves.evalLePow k f).support
  have hs : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s := fun P h => primeFactorsIff L hf h
  have e1 : {P : PlaceImpl k K | P.oneLeFinrank 1 f} = ↑(s.filter fun P => 1 ≤ P.valuationIdentity f) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, PlaceImpl.oneLeFinrank]
    constructor
    · rintro (h | h)
      · exact absurd h hf
      exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact Or.inr h
  have e2 : {P : PlaceImpl k K | ¬P.oneLeFinrank 0 f} = ↑(s.filter fun P => P.valuationIdentity f < 0) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, PlaceImpl.oneLeFinrank, not_or, not_le]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact ⟨hf, h⟩
  have c1 : (((s.filter fun P => 1 ≤ P.valuationIdentity f).card : ℕ) : ℤ) ≤ toNatInProof k f := by
    rw [toNatEqMax L hf s hs, ← maxIdentity_47 L hf s hs]
    calc (((s.filter fun P => 1 ≤ P.valuationIdentity f).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => 1 ≤ P.valuationIdentity f), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => 1 ≤ P.valuationIdentity f), max 0 (P.valuationIdentity f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ s, max 0 (P.valuationIdentity f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  have c2 : (((s.filter fun P => P.valuationIdentity f < 0).card : ℕ) : ℤ) ≤ toNatInProof k f := by
    rw [toNatEqMax L hf s hs]
    calc (((s.filter fun P => P.valuationIdentity f < 0).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => P.valuationIdentity f < 0), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => P.valuationIdentity f < 0), max 0 (-P.valuationIdentity f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (by
            have := (Finset.mem_filter.mp hP).2; omega)
      _ ≤ ∑ P ∈ s, max 0 (-P.valuationIdentity f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Finset.finite_toSet _
  · rw [e1, Set.ncard_coe_finset]; exact_mod_cast c1
  · rw [e2]; exact Finset.finite_toSet _
  · rw [e2, Set.ncard_coe_finset]; exact_mod_cast c2

theorem valuationIdentityBound_5 (f : K) (P : PlaceImpl k K) : (P.valuationIdentity f).natAbs ≤ toNatInProof k f := by
  by_cases hf : f = 0
  · rw [hf, valuationEqWithZero]; simp
  let s := (FunctionFieldCurves.evalLePow k f).support
  have hs : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s := fun P h => primeFactorsIff L hf h
  by_cases h0 : P.valuationIdentity f = 0
  · rw [h0]; simp
  have hP := hs P h0
  have a1 : max 0 (P.valuationIdentity f) ≤ (toNatInProof k f : ℤ) := by
    rw [toNatEqMax L hf s hs, ← maxIdentity_47 L hf s hs]
    exact Finset.single_le_sum (f := fun P : PlaceImpl k K => max 0 (P.valuationIdentity f))
      (fun _ _ => le_max_left _ _) hP
  have a2 : max 0 (-P.valuationIdentity f) ≤ (toNatInProof k f : ℤ) := by
    rw [toNatEqMax L hf s hs]
    exact Finset.single_le_sum (f := fun P : PlaceImpl k K => max 0 (-P.valuationIdentity f))
      (fun _ _ => le_max_left _ _) hP
  have a3 := le_max_right 0 (P.valuationIdentity f)
  have a4Impl := le_max_right 0 (-P.valuationIdentity f)
  omega

theorem iffLeRflSubmodule (f : K) (e : ℕ) :
    toNatInProof k f ≤ e ↔ ∃ E : EqnLocallyOpensToBaseData k K, 0 ≤ E ∧ E.asIdealEqP ≤ e ∧ f ∈ pImpl k E := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun _ => ⟨0, le_rfl, ?_, Submodule.zero_mem _⟩, fun _ => by
      rw [toNatEqZero]; exact Nat.zero_le _⟩
    simp [EqnLocallyOpensToBaseData.asIdealEqP]
  constructor
  · intro h
    refine ⟨(FunctionFieldCurves.evalLePow k f).mapRange (fun n => max 0 (-n)) (by simp), ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]; intro P; simp
    · have : EqnLocallyOpensToBaseData.asIdealEqP ((FunctionFieldCurves.evalLePow k f).mapRange (fun n => max 0 (-n)) (by simp)) =
          (FunctionFieldCurves.evalLePow k f).sumMax := by
        unfold EqnLocallyOpensToBaseData.asIdealEqP EqnLocallyOpensToBaseData.sumMax
        rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
      rw [this, ← toNatEqSumMax]; exact_mod_cast h
    · rw [L.placeCondition k K]; intro P
      right
      rw [Finsupp.mapRange_apply, valuationIdentityIdentity_4 L hf]
      simp only [max_def]; split_ifs <;> omega
  · rintro ⟨E, hE, hd, hm⟩
    rw [L.placeCondition k K] at hm
    have hEImpl : ∀ P, 0 ≤ E P := fun P => by simpa using Finsupp.le_def.mp hE P
    let s := (FunctionFieldCurves.evalLePow k f).support ∪ E.support
    have hs : ∀ P : PlaceImpl k K, P.valuationIdentity f ≠ 0 → P ∈ s := fun P h =>
      Finset.mem_union_left _ (primeFactorsIff L hf h)
    have h1 : (toNatInProof k f : ℤ) ≤ E.asIdealEqP := by
      rw [toNatEqMax L hf s hs, finsuppIdentity_4 E s Finset.subset_union_right]
      refine Finset.sum_le_sum fun P _ => ?_
      rcases hm P with h | h
      · exact absurd h hf
      have := hEImpl P
      simp only [max_def]; split_ifs <;> omega
    exact_mod_cast h1.trans hd

end Arithmetic.EffectiveFormImpl.MaxDefZifyTheory
