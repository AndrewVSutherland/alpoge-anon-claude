import P.ArithmeticHyperbolicity.BirationalValuations.ValuationIdentity

namespace Arithmetic.BombieriLang.ValuationSubringFiniteDimensionalTheory

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem valuationDistinct_23 {k : Type} [Field k] [CharZero k] [Algebra k E]
    (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O) {n : ℕ} (hn : n ≠ 0) :
    (n : E) ≠ 0 ∧ O.valuation (n : E) = 1 := by
  have h0 : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e : (n : E) = algebraMap k E n := (map_natCast _ n).symm
  have h1 : (n : E) ≠ 0 := by rw [e]; exact (map_ne_zero _).mpr h0
  refine ⟨h1, ?_⟩
  have a : O.valuation (n : E) ≤ 1 := (O.valuation_le_one_iff _).mpr (e ▸ hk _)
  have b : O.valuation ((n : E)⁻¹) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (by rw [e, ← map_inv₀]; exact hk _)
  rw [map_inv₀] at b
  have hvImpl : O.valuation (n : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr hvImpl)).mp b)

private theorem valuationDistinct_27 {k : Type} [Field k] [CharZero k] [Algebra k E]
    [FiniteDimensional K E] (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O) {β : E}
    (hsum : ∑ σ : E ≃ₐ[K] E, σ β = 0) {τ : E ≃ₐ[K] E} (hτ : τ β ≠ β) :
    ∃ γ : E, γ ≠ 0 ∧ (∃ σ : E ≃ₐ[K] E, σ γ ≠ γ) ∧
      ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ := by
  classical
  set v := O.valuation
  have hvImpl : ∀ (σ : E ≃ₐ[K] E) x, v (σ x) = v x := fun σ x => valuationIdentity_35 O σ (hσ σ) x
  have hβ : β ≠ 0 := by rintro rfl; exact hτ (map_zero τ)
  have hValuationDistinct_3 : v β ≠ 0 := (Valuation.ne_zero_iff _).mpr hβ
  let H : Subgroup (E ≃ₐ[K] E) :=
    { carrier := {σ | v (σ β - β) < v β}
      one_mem' := by
        simp only [Set.mem_ofPred_eq, AlgEquiv.one_apply, sub_self, map_zero]
        exact zero_lt_iff.mpr hValuationDistinct_3
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, AlgEquiv.mul_apply] at *
        have e : a (b β) - β = a (b β - β) + (a β - β) := by rw [map_sub]; ring
        rw [e]
        exact v.map_add_lt (by rwa [hvImpl]) ha
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at *
        have h2 : a⁻¹ (a β) = β := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
        have e : a⁻¹ β - β = a⁻¹ (β - a β) := by rw [map_sub, h2]
        rw [e, hvImpl, v.map_sub_swap]
        exact ha }
  obtain ⟨σ₀, hValuationGt⟩ : ∃ σ, σ ∉ H := by
    by_contra h
    push Not at h
    obtain ⟨-, hNMembership⟩ := valuationDistinct_23 O hk
      (Fintype.card_ne_zero (α := E ≃ₐ[K] E))
    have e : ∑ σ : E ≃ₐ[K] E, σ β =
        (Fintype.card (E ≃ₐ[K] E) : E) * β + ∑ σ : E ≃ₐ[K] E, (σ β - β) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; ring
    have hlt : v (∑ σ : E ≃ₐ[K] E, (σ β - β)) < v ((Fintype.card (E ≃ₐ[K] E) : E) * β) := by
      rw [map_mul, hNMembership, one_mul]
      exact v.map_sum_lt hValuationDistinct_3 (fun σ _ => h σ)
    have h3 := v.map_add_eq_of_lt_left hlt
    rw [← e, hsum, map_zero, map_mul, hNMembership, one_mul] at h3
    exact hValuationDistinct_3 h3.symm
  obtain ⟨hHn, hvH⟩ := valuationDistinct_23 O hk (Fintype.card_ne_zero (α := H))
  set γ : E := (Fintype.card H : E)⁻¹ * ∑ h : H, (h : E ≃ₐ[K] E) β with hγ
  have hMulMembership_2 : γ - β = (Fintype.card H : E)⁻¹ * ∑ h : H, ((h : E ≃ₐ[K] E) β - β) := by
    rw [hγ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hHn, one_mul]
  have hSubEqBy_10 : v (γ - β) < v β := by
    rw [hMulMembership_2, map_mul, map_inv₀, hvH, inv_one, one_mul]
    exact v.map_sum_lt hValuationDistinct_3 (fun h _ => h.2)
  have hValuationDistinct_14 : v γ = v β := by
    have h3 := v.map_add_eq_of_lt_left hSubEqBy_10
    rwa [show β + (γ - β) = γ by ring] at h3
  have hfix : ∀ σ ∈ H, σ γ = γ := by
    intro σ quotientAddGroup
    rw [hγ, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft (⟨σ, quotientAddGroup⟩ : H)) (fun h : H => (h : E ≃ₐ[K] E) β)
  have homogeneousComponentMemMove : ∀ σ ∉ H, v (σ γ - γ) = v γ := by
    intro σ quotientAddGroup
    have h1 : v (σ β - β) = v β := by
      refine le_antisymm ?_ (not_lt.mp quotientAddGroup)
      calc v (σ β - β) ≤ max (v (σ β)) (v β) := v.map_sub _ _
        _ = v β := by rw [hvImpl, max_self]
    have h2 : v (σ (γ - β) - (γ - β)) < v β := v.map_sub_lt (by rwa [hvImpl]) hSubEqBy_10
    have e : σ γ - γ = (σ β - β) + (σ (γ - β) - (γ - β)) := by rw [map_sub]; ring
    rw [e, v.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1, hValuationDistinct_14]
  refine ⟨γ, ?_, ⟨σ₀, ?_⟩, ?_⟩
  · intro h0
    rw [h0, map_zero] at hValuationDistinct_14
    exact hValuationDistinct_3 hValuationDistinct_14.symm
  · intro h
    have h3 := homogeneousComponentMemMove σ₀ hValuationGt
    rw [h, sub_self, map_zero] at h3
    exact hValuationDistinct_3 (hValuationDistinct_14.symm.trans h3.symm)
  · intro σ
    by_cases quotientAddGroup : σ ∈ H
    · exact Or.inl (hfix σ quotientAddGroup)
    · exact Or.inr (homogeneousComponentMemMove σ quotientAddGroup)
theorem valuationDistinct_14 {k : Type} [Field k] [CharZero k] [Algebra k E] [FiniteDimensional K E]
    (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {β : E} {τ : E ≃ₐ[K] E} (hτ : τ β ≠ β) : ∃ γ : E, γ ≠ 0 ∧ (∃ σ : E ≃ₐ[K] E, σ γ ≠ γ) ∧
      ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ := by
  classical
  obtain ⟨hN, -⟩ := valuationDistinct_23 O hk (Fintype.card_ne_zero (α := E ≃ₐ[K] E))
  set m : E := (Fintype.card (E ≃ₐ[K] E) : E)⁻¹ * ∑ σ : E ≃ₐ[K] E, σ β with hMEqAdd
  have hm : ∀ ρ : E ≃ₐ[K] E, ρ m = m := by
    intro ρ
    rw [hMEqAdd, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft ρ) (fun σ : E ≃ₐ[K] E => σ β)
  have hs : ∑ σ : E ≃ₐ[K] E, σ (β - m) = 0 := by
    simp only [map_sub, hm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [hMEqAdd, ← mul_assoc, mul_inv_cancel₀ hN, one_mul, sub_self]
  have hτ' : τ (β - m) ≠ β - m := by
    rw [map_sub, hm]
    intro h
    exact hτ (sub_left_injective h)
  exact valuationDistinct_27 O hk hσ hs hτ'

end Arithmetic.BombieriLang.ValuationSubringFiniteDimensionalTheory
