import P.EffectiveVojtaInequality.HeightBounds.ArithmeticCondition

noncomputable section
namespace Arithmetic.TangentFormHeights.ValuationConditionCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module V V.valuationInProof Finset

private theorem addEqOne_21 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {a : F}
    (ha : w a < 1) : w (a + 1) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w _ _).trans (max_le ha.le (by simp))
  · by_contra h2
    push_neg at h2
    have h3 : w (1 : F) ≤ max (w (a + 1)) (w (-a)) := by
      have := FinitePlace.add_le w (a + 1) (-a)
      simpa using this
    rw [map_one, map_neg_eq_map] at h3
    have := max_lt h2 ha
    linarith

open Classical in
theorem leadLeRfl : ArithmeticCondition_516 := by
  intro hLP S Λ lead hl F _ _ x v h hN hΛ w
  obtain ⟨fromBlocksIdentity, I, hI, hbl, hle, hxb, hsup, hfr⟩ := hLP S Λ lead hl F x v h hN hΛ w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact CoeApplyMapNegEqMapTheory.sumLeM w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if w (x (I t) / x (fromBlocksIdentity (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have hcvImpl : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if w (x (I t) / x (fromBlocksIdentity (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hr : ∀ t, w (x (I t) / x (fromBlocksIdentity (S.β (.inl t)))) ≤ 1 := fun t => by
    rw [map_div₀]
    exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
  have hout : ∀ t : S.LeadInlCarrier lead, I t.1 ∉ Λ → w (S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t) = 1 := by
    intro t ht
    simp only [System.inlInProof_8, hcvImpl, if_neg ht]
    split_ifs with h1
    · simpa using h1
    · exact addEqOne_21 w (lt_of_le_of_ne (hr t.1) h1)
  have hinImpl : ∀ t : S.LeadInlCarrier lead, I t.1 ∈ Λ →
      S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t = x (I t.1) / x (fromBlocksIdentity (S.β (.inl t.1))) := by
    intro t ht
    simp only [System.inlInProof_8, hcvImpl, if_pos ht]
    simp
  have hu : ∀ t, S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t ≠ 0 := by
    intro t
    by_cases ht : I t.1 ∈ Λ
    · rw [hinImpl t ht]
      exact div_ne_zero (hΛ _ ht) (hxb t.1)
    · intro h0
      have := hout t ht
      rw [h0, map_zero] at this
      exact zero_ne_one this
  have hc0 : ∀ t : S.LeadInlCarrier lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  obtain ⟨hJ0Impl, hbound⟩ := hfr c hc0 hu
  refine ⟨(fromBlocksIdentity, I, c), ⟨hJ0Impl, hu⟩, ?_, fun I' J' hI' hJ' => ?_⟩
  · rintro ⟨t, ht⟩
    by_cases hCase_2 : I t.1 ∈ Λ
    · refine ⟨I t.1, hCase_2, fromBlocksIdentity (S.β (.inl t.1)), (hbl t.1).trans (hI t.1).symm, ?_⟩
      rw [hinImpl t hCase_2] at ht
      have hlt := lt_of_le_of_ne (hr t.1) ht
      rw [map_div₀] at hlt
      exact (div_lt_one (w.1.pos (hxb t.1))).mp hlt
    · exact absurd (hout t hCase_2) ht
  · have hU : (∏ t : S.LeadInlCarrier lead, if I t.1 ∈ Λ then 1 else w.1 (S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t)) = 1 :=
      Finset.prod_eq_one fun t _ => by
        split_ifs with ht
        · rfl
        · exact hout t ht
    calc w (matrixInProof_80 Λ x v I' J') = w.1 (matrixInProof_80 Λ x v I' J') := rfl
      _ ≤ _ := hbound I' J' hI' hJ'
      _ = _ := by
        rw [hU]
        simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end Arithmetic.TangentFormHeights.ValuationConditionCondition
