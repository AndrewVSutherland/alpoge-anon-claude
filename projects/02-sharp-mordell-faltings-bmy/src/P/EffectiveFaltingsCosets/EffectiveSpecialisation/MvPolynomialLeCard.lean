module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialIdentity

@[expose] public section

namespace Corollaries.GeneratedCotangent.EffectiveFormImpl

open MvPolynomial Arithmetic.V.EffectiveForm

private theorem mvPolynomialLeCard_8 {ι F : Type} [Fintype ι] [Field F]
    [CharZero F] {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (w : ℕ → ℕ)
    (n : ℕ) :
    ∀ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), T.card = n → j + T.card ≤ T₀.card →
      T ⊆ T₀ → AevalPderivCondition T ρ x → (∀ i ∉ T, Bounded ((maxInProof_17 w)^[j] m₀) (ρ i)) →
      (∀ i ∉ T₀, ρ i = ρ₀ i) →
      ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
        AevalPderivCondition T ρ x ∧ (∀ i ∉ T, Bounded ((maxInProof_17 w)^[j] m₀) (ρ i)) ∧
        (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ Exceptional (w ((maxInProof_17 w)^[j] m₀)) fun t : T => x t := by
  classical
  induction n with
  | zero =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : Exceptional (w ((maxInProof_17 w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, -⟩ := mvPolynomialIdentity_192 hx hb hex
      rw [Finset.card_eq_zero] at hn
      simp [hn] at hs
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩
  | succ n ih =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : Exceptional (w ((maxInProof_17 w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, ρ', hx', hb', hLamBound_4⟩ := mvPolynomialIdentity_192 hx hb hex
      have hcard : (T.erase s).card = n := by rw [Finset.card_erase_of_mem hs]; omega
      refine ih (j + 1) (T.erase s) ρ' hcard (by omega) ((Finset.erase_subset s T).trans hT) hx'
        ?_ ?_
      · intro i hi
        rw [Function.iterate_succ_apply']
        exact hb' i hi
      · intro i hi
        rw [hLamBound_4 i fun h => hi (hT h), hρ i hi]
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩

theorem mvPolynomialLeCard_2 {ι F : Type} [Fintype ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}
    (hx : AevalPderivCondition T₀ ρ₀ x) (hρ : ∀ i ∉ T₀, Bounded m₀ (ρ₀ i)) (w : ℕ → ℕ) :
    ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
      AevalPderivCondition T ρ x ∧ (∀ i ∉ T, Bounded ((maxInProof_17 w)^[j] m₀) (ρ i)) ∧
      (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ Exceptional (w ((maxInProof_17 w)^[j] m₀)) fun t : T => x t :=
  mvPolynomialLeCard_8 w T₀.card 0 T₀ ρ₀ rfl (by simp) subset_rfl hx
    (by simpa using hρ) fun _ _ => rfl

end Corollaries.GeneratedCotangent.EffectiveFormImpl
