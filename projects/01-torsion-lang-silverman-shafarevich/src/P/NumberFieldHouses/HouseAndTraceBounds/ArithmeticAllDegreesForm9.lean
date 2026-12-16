import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

namespace Arithmetic.AllDegreesForm

open Finset

private lemma degreeIff_3 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma degreeBoundInProof {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma addStrictBound_7 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def degreeInProof_4 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma degreeStrictBound_3 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ addSubmonoidIffCoeff r m)
    (hν : ν ∈ addSubmonoidIffCoeff r m) (h : DegreeMvPolynomialCondition i₁ i₂ ν μ) : degreeInProof_4 m i₁ i₂ ν < degreeInProof_4 m i₁ i₂ μ := by
  have hμm := (degreeIff_3.1 hμ).2
  have hSubmoduleChartIdentity_3 := (degreeIff_3.1 hν).2
  have hμ₁ := degreeBoundInProof μ i₁
  have hμ₂ := degreeBoundInProof μ i₂
  have hν₁ := degreeBoundInProof ν i₁
  have hν₂ := degreeBoundInProof ν i₂
  unfold degreeInProof_4
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact addStrictBound_7 (addStrictBound_7 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact addStrictBound_7 (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def finsuppEquivMapDomain {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma equivIdentity_21 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    finsuppEquivMapDomain i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [finsuppEquivMapDomain, Finsupp.equivMapDomain_apply]

private lemma degreeIdentity_8 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (finsuppEquivMapDomain i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, equivIdentity_21]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma equivIdentityEq {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    finsuppEquivMapDomain i₁ i₂ (finsuppEquivMapDomain i₁ i₂ μ) = μ := by
  ext j
  simp [equivIdentity_21]

private def rangeBiUnion_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma degreeIff_6 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ rangeBiUnion_2 r k ↔ μ.degree ≤ k := by
  simp only [rangeBiUnion_2, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma cardLePow_53 (r k : ℕ) : (rangeBiUnion_2 r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : rangeBiUnion_2 r 0 ⊆ {0} := by
      intro μ hμ
      rw [degreeIff_6, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : rangeBiUnion_2 r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ rangeBiUnion_2 r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [degreeIff_6] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, degreeIff_6.2 hk⟩, by simp⟩
      · have hNeInProof : ∃ i, μ i ≠ 0 := by
          by_contra hallImpl
          simp only [not_exists, not_not] at hallImpl
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => hallImpl i] at hk
          omega
        obtain ⟨i, hi⟩ := hNeInProof
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have haddImpl : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have hdegImpl : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← haddImpl]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ rangeBiUnion_2 r k := degreeIff_6.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using haddImpl
    calc (rangeBiUnion_2 r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (rangeBiUnion_2 r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma finsuppIdentity_69 {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem codeEquivFin : RankInjOnCondition := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := addSubmonoidIffCoeff r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have hcode : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => degreeInProof_4 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hkeyImpl : degreeInProof_4 m i₁ i₂ μ = degreeInProof_4 m i₁ i₂ ν := by
        rcases lt_trichotomy (degreeInProof_4 m i₁ i₂ μ) (degreeInProof_4 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (addStrictBound_7 hlt (hcode μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (addStrictBound_7 hgt (hcode ν hν)))
      have hc : code μ = code ν := by
        simp only [hkeyImpl] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact addStrictBound_7 (degreeStrictBound_3 hμ hν h) (hcode ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (finsuppEquivMapDomain i₁ i₂) (finsuppEquivMapDomain i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [degreeIff_3, degreeIdentity_8]
      exact degreeIff_3.1 hμ
    · intro μ hμ
      rw [degreeIff_3, degreeIdentity_8]
      exact degreeIff_3.1 hμ
    · intro μ _
      exact equivIdentityEq i₁ i₂ μ
    · intro μ _
      exact equivIdentityEq i₁ i₂ μ
    · intro μ _
      rw [degreeIdentity_8, equivIdentity_21, Equiv.swap_apply_right]
  · calc (addSubmonoidIffCoeff r m).card ≤ (rangeBiUnion_2 r m).card := by
          refine card_le_card fun μ hμ => degreeIff_6.2 ?_
          exact (degreeIff_3.1 hμ).2.le
      _ ≤ (r + 1) ^ m := cardLePow_53 r m
  · have hsub : (addSubmonoidIffCoeff r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨hSingleEqFinsupp, hdegImpl⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (finsuppIdentity_69 hdegImpl).symm⟩
      rw [mem_Ico, ← hdegImpl]
      exact degreeIff_3.1 hSingleEqFinsupp
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem arithmeticAllDegreesForm_45 : RankInjOnCondition := codeEquivFin

end Arithmetic.AllDegreesForm
