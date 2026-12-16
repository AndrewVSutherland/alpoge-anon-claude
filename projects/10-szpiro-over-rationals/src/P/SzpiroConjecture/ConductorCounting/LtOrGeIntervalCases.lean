module
public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private lemma powIff_72 {p m n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m])
    (hn : n ≤ m) : (p : ℤ) ^ n ∣ a ↔ (p : ℤ) ^ n ∣ b := by
  have hd : (p : ℤ) ^ n ∣ b - a := (pow_dvd_pow _ hn).trans h.dvd
  exact ⟨fun ha => by simpa using dvd_add ha hd, fun hb => by simpa using dvd_sub hb hd⟩

private lemma iffPowIff {p m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m]) (hm : 1 ≤ m) :
    (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  simpa using powIff_72 h hm

private lemma zMOD_2 {m A B A' B' : ℤ} (hA : A ≡ A' [ZMOD m]) (hB : B ≡ B' [ZMOD m]) :
    negCubicDiscr A B ≡ negCubicDiscr A' B' [ZMOD m] := by
  unfold negCubicDiscr
  exact ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private lemma padicValIntDistinct_2 {p m : ℕ} [Fact p.Prime] {D D' : ℤ}
    (h : D ≡ D' [ZMOD (p : ℤ) ^ m]) (hD : D ≠ 0) (hm : padicValInt p D < m) :
    D' ≠ 0 ∧ padicValInt p D' = padicValInt p D := by
  have hk := (powIff_72 h hm.le).1 ((padicValInt_dvd_iff _ _).2 (Or.inr le_rfl))
  have hk1Impl : ¬ (p : ℤ) ^ (padicValInt p D + 1) ∣ D' := by
    rw [← powIff_72 h hm, padicValInt_dvd_iff]
    omega
  have hD' : D' ≠ 0 := by
    rintro rfl
    exact hk1Impl (dvd_zero _)
  rw [padicValInt_dvd_iff] at hk hk1Impl
  exact ⟨hD', le_antisymm (by omega) (hk.resolve_left hD')⟩

variable {p m : ℕ} {A B A' B' : ℤ}

private lemma iffUnfoldPowIff_2 (hm : 2 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : CorollariesCondition_20 p A B ↔ CorollariesCondition_20 p A' B' := by
  unfold CorollariesCondition_20
  rw [powIff_72 (zMOD_2 hA hB) hm, iffPowIff hA (by omega),
    powIff_72 hB hm]

private lemma iffUnfoldPowIff (hm : 6 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : CorollariesConductorCountCondition p A B ↔ CorollariesConductorCountCondition p A' B' := by
  unfold CorollariesConductorCountCondition
  rw [powIff_72 hA (by omega), powIff_72 hB hm]

private lemma unfoldZMODEq (hm : 1 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : corollariesInProof_14 p A B = corollariesInProof_14 p A' B' := by
  unfold corollariesInProof_14
  simp only [iffPowIff (zMOD_2 hA hB) hm, iffPowIff hA hm]

private lemma unfoldLe_17 : corollariesInProof_14 p A B ≤ 2 := by
  unfold corollariesInProof_14
  split_ifs <;> omega

private lemma addDistinct_20 {e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)]) (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)])
    (h : negCubicDiscr A B ≠ 0 ∧ CorollariesCondition_20 p A B ∧ CorollariesConductorCountCondition p A B ∧ corollariesInProof_31 p A B + 2 = e) :
    negCubicDiscr A' B' ≠ 0 ∧ CorollariesCondition_20 p A' B' ∧ CorollariesConductorCountCondition p A' B' ∧
      corollariesInProof_31 p A' B' + 2 = e := by
  obtain ⟨hD, hs, hr, hi⟩ := h
  have hT := unfoldZMODEq (by omega) hA hB
  have hle : corollariesInProof_14 p A B ≤ 2 := unfoldLe_17
  unfold corollariesInProof_31 at hi ⊢
  have hvImpl : padicValIntInProof_2 p A B < 6 * e := by omega
  obtain ⟨hD', hv'⟩ := padicValIntDistinct_2 (zMOD_2 hA hB) hD hvImpl
  have hv'' : padicValIntInProof_2 p A' B' = padicValIntInProof_2 p A B := hv'
  refine ⟨hD', (iffUnfoldPowIff_2 (by omega) hA hB).1 hs,
    (iffUnfoldPowIff (by omega) hA hB).1 hr, ?_⟩
  rw [hv'', ← hT]
  exact hi

theorem ltOrGeIntervalCases : PrimeZMODCondition := by
  intro f hf p hp e A B A' B' hA hB
  have := Fact.mk hp
  obtain he | he := Nat.lt_or_ge e 2
  · refine ⟨?_, fun _ => by simp [corollariesConductorCount_2, he]⟩
    interval_cases e
    · simp [corollariesInProof_19]
    · have hs := iffUnfoldPowIff_2 (by norm_num) hA hB
      by_cases h : CorollariesCondition_20 p A B
      · simp [corollariesInProof_19, h, hs.1 h]
      · simp [corollariesInProof_19, h, mt hs.2 h]
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ 1 := by omega
  have hiff : (negCubicDiscr A B ≠ 0 ∧ CorollariesCondition_20 p A B ∧ CorollariesConductorCountCondition p A B ∧
      corollariesInProof_31 p A B + 2 = e) ↔ (negCubicDiscr A' B' ≠ 0 ∧ CorollariesCondition_20 p A' B' ∧
      CorollariesConductorCountCondition p A' B' ∧ corollariesInProof_31 p A' B' + 2 = e) :=
    ⟨addDistinct_20 he hA hB, addDistinct_20 he hA.symm hB.symm⟩
  have hLtInProof_10 : corollariesInProof_19 p e A B = corollariesInProof_19 p e A' B' := by
    simp only [corollariesInProof_19, h0, h1, ↓reduceIte]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  refine ⟨hLtInProof_10, fun hNeInProof => ?_⟩
  have hc : negCubicDiscr A B ≠ 0 ∧ CorollariesCondition_20 p A B ∧ CorollariesConductorCountCondition p A B ∧
      corollariesInProof_31 p A B + 2 = e := by
    by_contra hc
    exact hNeInProof (by simp only [corollariesInProof_19, h0, h1, ↓reduceIte, hc])
  by_cases hPBound : p < 5
  · have hPowBound_93 : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all (config := {decide := true})
    have hT : corollariesInProof_14 p A B = 0 := by simp [corollariesInProof_14, hPBound]
    have hmodImpl : 6 * (padicValIntInProof_2 p A B + 2) = 6 * e := by
      have := hc.2.2.2
      unfold corollariesInProof_31 at this
      omega
    have hfeq := hf p hPowBound_93 A B A' B' hc.1 (hmodImpl ▸ hA) (hmodImpl ▸ hB)
    simp only [corollariesConductorCount_2, hfeq]
  · simp [corollariesConductorCount_2, hPBound]

end Corollaries.ConductorCount
