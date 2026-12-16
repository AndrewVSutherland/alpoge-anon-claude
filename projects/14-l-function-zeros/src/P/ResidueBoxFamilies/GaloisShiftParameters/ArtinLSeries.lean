module

public import P.ResidueBoxFamilies.GaloisShiftParameters.UnivFilter
public import P.ResidueBoxFamilies.GaloisShiftParameters.AddSubgroupMatrixZMod
public import P.ResidueBoxFamilies.GaloisShiftParameters.MatrixEqLog

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure InjectiveNumData (F : Type) where
  CutOutInWeightContainsSpecial : ℕ → ℕ
  Bc : ℕ → ℕ
  Q : ℕ → ℕ
  g : ∀ n, Fin (CutOutInWeightContainsSpecial n) → ℤ → ℕ
  g' : ∀ n, Fin (Bc n) → Bool → ℤ → ℕ
  y : ∀ n, Fin (CutOutInWeightContainsSpecial n) × Fin (Q n) → F
  injectiveInProof_139 : ∀ n, Function.Injective (y n)

def evalEqZero_8 (naturalInProof_56 : ℕ) (f : ℤ → ℕ) : ℕ → ℕ := fun j => f ((naturalInProof_56 : ℤ) - 1 - j)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def InjectiveNumData.ρ (D : InjectiveNumData F) (n : ℕ) (u : F) : Option (Fin (D.CutOutInWeightContainsSpecial n)) :=
  if h : ∃ p, D.y n p = u then some (Classical.choose h).1 else none

abbrev NumCarrier (D : InjectiveNumData F) (num : ι → ℕ) : Type :=
  Σ k : ι, F × Fin (D.Q (num k)) × (Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k)))

abbrev NumCarrier_2 (D : InjectiveNumData F) (num : ι → ℕ) : Type :=
  (F × F) ⊕ (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Bc (num k)))

def numCarrierNum_2 (D : InjectiveNumData F) (e : ι → F) (num : ι → ℕ) : NumCarrier D num → NumCarrier_2 D num
  | ⟨k, a, r, .inl t⟩ => .inl (a, D.y (num k) (t, r) - a * e k)
  | ⟨k, a, r, .inr t⟩ => .inr ⟨k, a, r, t⟩

open Classical in
noncomputable def numCarrierNum (D : InjectiveNumData F) (num : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L)) (naturalInProof_56 : ℕ) :
    NumCarrier D num → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  | ⟨k, _, _, .inl t⟩ => fun τ => if τ = lab k then evalEqZero_8 naturalInProof_56 (D.g (num k) t) else fun _ => 0
  | ⟨k, _, _, .inr t⟩ => fun τ => evalEqZero_8 naturalInProof_56 (D.g' (num k) t (decide (τ = lab k)))

def artinLSeries_18 (D : InjectiveNumData F) (naturalInProof_56 : ℕ) (n : ℕ) (t : Fin (D.CutOutInWeightContainsSpecial n)) (j : ℕ) : ℝ :=
  (evalEqZero_8 naturalInProof_56 (D.g n t) j : ℝ)

theorem numEqLab (D : InjectiveNumData F) (e : ι → F) (he : Function.Injective e) (lab : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (naturalInProof_56 : ℕ) (η : ℝ) (a b : F) :
    univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inl (a, b)) =
      artinLSeries_29 e (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start) (a, b) := by
  classical
  funext τ u
  simp only [univFilter_15, artinLSeries_29, addSubgroupMatrixZMod, Finset.sum_apply]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hex : ∃ p, D.y (num k) p = a * e k + b
  · obtain ⟨p₀, hp₀⟩ := hex
    have hρ : D.ρ (num k) (a * e k + b) = some p₀.1 := by
      unfold InjectiveNumData.ρ
      rw [dif_pos ⟨p₀, hp₀⟩]
      have hc := Classical.choose_spec (⟨p₀, hp₀⟩ : ∃ p, D.y (num k) p = a * e k + b)
      rw [D.injectiveInProof_139 (num k) (hc.trans hp₀.symm)]
    rw [Finset.sum_eq_single (a, p₀.2, .inl p₀.1)]
    · have hAddBound_18 : numCarrierNum_2 D e num ⟨k, a, p₀.2, .inl p₀.1⟩ = .inl (a, b) := by
        simp [numCarrierNum_2, hp₀]
      rw [if_pos hAddBound_18, hρ]
      by_cases hτ : τ = lab k
      · subst hτ
        simp [numCarrierNum, artinLSeries_31]
        try rfl
      · have hτ' : ¬lab k = τ := fun h => hτ h.symm
        simp [numCarrierNum, hτ, hτ', polyInProof]
    · rintro ⟨a', r, x⟩ _ hNeInProof
      split_ifs with hb
      · exfalso
        apply hNeInProof
        rcases x with t | t
        · simp only [numCarrierNum_2, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          have hy : D.y (num k) (t, r) = D.y (num k) p₀ := by
            rw [hp₀]; linear_combination hb2
          have := D.injectiveInProof_139 _ hy
          subst this
          rfl
        · simp [numCarrierNum_2] at hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hρ : D.ρ (num k) (a * e k + b) = none := by
      unfold InjectiveNumData.ρ
      rw [dif_neg hex]
    rw [hρ, Finset.sum_eq_zero]
    · simp [artinLSeries_31, polyInProof]
    · rintro ⟨a', r, x⟩ _
      split_ifs with hb
      · exfalso
        rcases x with t | t
        · simp only [numCarrierNum_2, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          exact hex ⟨(t, r), by linear_combination hb2⟩
        · simp [numCarrierNum_2] at hb
      · rfl

open Classical in
theorem numEqPoly (D : InjectiveNumData F) (e : ι → F) (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    (naturalInProof_56 : ℕ) (η : ℝ) (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.Bc (num k))) :
    univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inr ⟨k, a, r, t⟩) =
      fun τ u => polyInProof η (fun j => (evalEqZero_8 naturalInProof_56 (D.g' (num k) t (decide (τ = lab k))) j : ℝ))
        (start k) u := by
  funext τ u
  simp only [univFilter_15]
  rw [Finset.sum_eq_single_of_mem (⟨k, a, r, .inr t⟩ : NumCarrier D num)]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try rfl
  · intro n hn hNeInProof
    exfalso
    apply hNeInProof
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    have hn' := hn
    obtain ⟨k', a', r', x⟩ := n
    rcases x with t' | t'
    · simp [numCarrierNum_2] at hn'
    · simp only [numCarrierNum_2, Sum.inr.injEq] at hn'
      cases hn'
      rfl

theorem cardIdentity_136 (D : InjectiveNumData F) (num : ι → ℕ) :
    Fintype.card (NumCarrier D num) =
      ∑ k, Fintype.card F * (D.Q (num k) * (D.CutOutInWeightContainsSpecial (num k) + D.Bc (num k))) := by
  simp [NumCarrier, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum]

theorem cardIdentity_96 (D : InjectiveNumData F) (num : ι → ℕ) :
    Fintype.card (NumCarrier_2 D num) =
      Fintype.card F ^ 2 + ∑ k, Fintype.card F * (D.Q (num k) * D.Bc (num k)) := by
  simp [NumCarrier_2, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, sq]

theorem univLeCard_21 (D : InjectiveNumData F) (e : ι → F) (num : ι → ℕ) (b : NumCarrier_2 D num) :
    (Finset.univ.filter fun n : NumCarrier D num => numCarrierNum_2 D e num n = b).card ≤ Fintype.card ι := by
  calc _ ≤ (Finset.univ : Finset ι).card := by
        have key : ∀ n n' : NumCarrier D num, numCarrierNum_2 D e num n = numCarrierNum_2 D e num n' → n.1 = n'.1 → n = n' := by
          intro n n' hb hk
          obtain ⟨k, a, r, x⟩ := n
          obtain ⟨k', a', r', x'⟩ := n'
          simp only at hk
          subst hk
          rcases x with t | t <;> rcases x' with t' | t'
          · simp only [numCarrierNum_2, Sum.inl.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, hb2⟩ := hb
            have := D.injectiveInProof_139 _ (sub_left_injective hb2)
            simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            rfl
          · simp [numCarrierNum_2] at hb
          · simp [numCarrierNum_2] at hb
          · simp only [numCarrierNum_2, Sum.inr.injEq] at hb
            cases hb
            rfl
        refine Finset.card_le_card_of_injOn (fun n => n.1) (fun _ _ => Finset.mem_univ _) ?_
        intro n hn n' hn' hk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn hn'
        exact key n n' (hn.trans hn'.symm) hk
    _ = Fintype.card ι := Finset.card_univ

theorem labDistinct_2 (D : InjectiveNumData F) (e : ι → F) (num : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L)) (naturalInProof_56 : ℕ)
    (n n' : NumCarrier D num) (hNeInProof : n ≠ n') (hb : numCarrierNum_2 D e num n = numCarrierNum_2 D e num n') (τ : L ≃ₐ[ℚ] L)
    (h1 : ∃ j, numCarrierNum L D num lab naturalInProof_56 n τ j ≠ 0) (h2 : ∃ j, numCarrierNum L D num lab naturalInProof_56 n' τ j ≠ 0) :
    n.1 ≠ n'.1 ∧ lab n.1 = τ ∧ lab n'.1 = τ := by
  have hl : ∀ (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.CutOutInWeightContainsSpecial (num k))),
      (∃ j, numCarrierNum L D num lab naturalInProof_56 ⟨k, a, r, .inl t⟩ τ j ≠ 0) → lab k = τ := by
    rintro k a r t ⟨j, hj⟩
    by_contra hNeInProof
    have : τ ≠ lab k := fun h => hNeInProof h.symm
    simp [numCarrierNum, this] at hj
  obtain ⟨k, a, r, x⟩ := n
  obtain ⟨k', a', r', x'⟩ := n'
  rcases x with t | t <;> rcases x' with t' | t'
  · refine ⟨?_, hl k a r t h1, hl k' a' r' t' h2⟩
    intro hk
    simp only at hk
    subst hk
    apply hNeInProof
    simp only [numCarrierNum_2, Sum.inl.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, hb2⟩ := hb
    have := D.injectiveInProof_139 _ (sub_left_injective hb2)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · simp [numCarrierNum_2] at hb
  · simp [numCarrierNum_2] at hb
  · simp only [numCarrierNum_2, Sum.inr.injEq] at hb
    cases hb
    exact absurd rfl hNeInProof

end ArtinLSeries.SubTranscendentalCondition
