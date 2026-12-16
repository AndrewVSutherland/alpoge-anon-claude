module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition8

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private theorem rIdentity_17 {L σ : Type*} [Field L] (i : L →+* ℂ)
    (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ Q ∈ I, Q ≠ 0 → Q.support.card = n → ∃ R ∈ I, R ≠ 0 ∧ R.support ⊆ Q.support ∧
      ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro Q hQ hAevalGtElim hn
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hAevalGtElim)
  have hc : Q.coeff m ≠ 0 := mem_support_iff.mp hm
  set Q' := C (Q.coeff m)⁻¹ * Q with hQ'
  have hMulMemLeftIdentity : Q' ∈ I := I.mul_mem_left _ hQ
  have hcoeff : ∀ k, Q'.coeff k = (Q.coeff m)⁻¹ * Q.coeff k := fun k => coeff_C_mul _ _ _
  have hsupp : Q'.support = Q.support := by
    ext k
    simp [mem_support_iff, hcoeff, hc]
  have hm1 : Q'.coeff m = 1 := by rw [hcoeff]; exact inv_mul_cancel₀ hc
  by_cases h : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → Q'.map (φ : ℂ →+* ℂ) = Q'
  · refine ⟨Q', hMulMemLeftIdentity, fun h0 => ?_, by rw [hsupp], h⟩
    rw [h0] at hm1
    simp at hm1
  · simp only [not_forall, exists_prop] at h
    obtain ⟨φ, hφ, hNeInProof⟩ := h
    set D := Q' - Q'.map (φ : ℂ →+* ℂ) with hD
    have valuationSubringInProof_116 : D ∈ I := I.sub_mem hMulMemLeftIdentity (hI φ hφ Q' hMulMemLeftIdentity)
    have hD0 : D ≠ 0 := sub_ne_zero.mpr (Ne.symm hNeInProof)
    have hDn : ∀ k, D.coeff k = Q'.coeff k - φ (Q'.coeff k) := fun k => by
      simp [hD, coeff_map]
    have hDsub : D.support ⊆ Q.support.erase m := by
      intro k hk
      rw [mem_support_iff] at hk
      rw [Finset.mem_erase]
      constructor
      · rintro rfl
        apply hk
        rw [hDn, hm1, map_one, sub_self]
      · rw [← hsupp, mem_support_iff]
        intro h0
        apply hk
        rw [hDn, h0, map_zero, sub_zero]
    have hlt : D.support.card < n :=
      hn ▸ lt_of_le_of_lt (Finset.card_le_card hDsub) (Finset.card_erase_lt_of_mem hm)
    obtain ⟨R, hRI, hR0Impl, hRs, hSubmoduleMatrixEqSpan⟩ := ih _ hlt D valuationSubringInProof_116 hD0 rfl
    exact ⟨R, hRI, hR0Impl, hRs.trans (hDsub.trans (Finset.erase_subset _ _)), hSubmoduleMatrixEqSpan⟩

private theorem rMemIdeal (hfix : NumberFieldRangeCondition) {L σ : Type} [Field L]
    [NumberField L] (i : L →+* ℂ) (I : Ideal (MvPolynomial σ ℂ)) {R : MvPolynomial σ ℂ}
    (hRI : R ∈ I) (hR : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R) :
    R ∈ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I) := by
  have hrange : R ∈ Set.range (MvPolynomial.map i) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨k, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    refine hfix L i _ fun φ hφ => ?_
    simpa [coeff_map] using congrArg (fun p : MvPolynomial σ ℂ => p.coeff k) (hR φ hφ)
  obtain ⟨q, rfl⟩ := hrange
  exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr hRI)

private theorem supportEqIdeal (hfix : NumberFieldRangeCondition) {L σ : Type}
    [Field L] [NumberField L] (i : L →+* ℂ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ P ∈ I, P.support.card = n →
      P ∈ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro P hP hn
  by_cases hP0 : P = 0
  · rw [hP0]
    exact Ideal.zero_mem _
  obtain ⟨R, hRI, hR0Impl, hRs, hSubmoduleMatrixEqSpan⟩ := rIdentity_17 i I hI _ P hP hP0 rfl
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hR0Impl)
  have isLtInProof_6 : R.coeff m ≠ 0 := mem_support_iff.mp hm
  have hIdealEqSubmonoid := rMemIdeal hfix i I hRI hSubmoduleMatrixEqSpan
  set P' := P - C (P.coeff m * (R.coeff m)⁻¹) * R with hP'
  have hSubMemIdentity_5 : P' ∈ I := I.sub_mem hP (I.mul_mem_left _ hRI)
  have hcoe : ∀ k, P'.coeff k = P.coeff k - P.coeff m * (R.coeff m)⁻¹ * R.coeff k := fun k => by
    rw [hP', coeff_sub, coeff_C_mul]
  have hSupportEqBy_24 : P'.support ⊆ P.support.erase m := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [Finset.mem_erase]
    constructor
    · rintro rfl
      apply hk
      rw [hcoe, mul_assoc, inv_mul_cancel₀ isLtInProof_6, mul_one, sub_self]
    · rw [mem_support_iff]
      intro h0
      apply hk
      have aevalCoeff_5 : R.coeff k = 0 := by
        by_contra h'
        exact mem_support_iff.mp (hRs (mem_support_iff.mpr h')) h0
      rw [hcoe, h0, aevalCoeff_5, mul_zero, sub_zero]
  have hlt : P'.support.card < n :=
    hn ▸ lt_of_le_of_lt (Finset.card_le_card hSupportEqBy_24) (Finset.card_erase_lt_of_mem (hRs hm))
  have hCardEraseLtOfMem := ih _ hlt P' hSubMemIdentity_5 rfl
  have hsum : P = P' + C (P.coeff m * (R.coeff m)⁻¹) * R := by
    rw [hP', sub_add_cancel]
  rw [hsum]
  exact Ideal.add_mem _ hCardEraseLtOfMem (Ideal.mul_mem_left _ _ hIdealEqSubmonoid)

theorem arithmeticAbelianHeights_215 : ArithmeticAbelianHeightsCondition_245 := by
  intro hfix L _ _ i ι _ I hI P hP
  exact supportEqIdeal hfix i I hI _ P hP rfl

end Arithmetic.AbelianHeights
