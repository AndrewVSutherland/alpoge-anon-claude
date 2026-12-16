module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition
public import P.DiophantineApplications.RationalDistanceHeights.IsFractionRingDivSurjective
public import P.DiophantineApplications.ConsecutiveSquareValues.FinrankModCast2
public import P.DiophantineApplications.ConsecutiveSquareValues.DivNonnegHeight

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial AbcStatement Arithmetic.V.EffectiveForm

private theorem addBound_504 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    50 * (g + 1) + 3 * G (g + 40) ≤ G' g := by
  have h₀ := hG.1.powBoundInProof_7 g
  have h₀' : 1000 ≤ G^[3] g := hG.1.up h₀ (by norm_num)
  have h₁ : g + 40 ≤ G^[3] g := hG.1.add_memInProof (hG.1.bLePow 2 g) (by omega)
  have h₂ : 3 * G (g + 40) ≤ G^[5] g :=
    hG.1.mulLeMax (hG.1.up (i := 3) (by omega) (by norm_num)) (hG.1.powBoundInProof_4 h₁)
  have h₃ : 50 * (g + 1) ≤ G^[4] g := hG.1.mulLeMax (by omega) (by omega)
  exact hG.le (hG.1.add_memInProof (hG.1.up h₃ (by norm_num)) h₂) (by norm_num)

open scoped Classical in
theorem hcountUnivImage : LiftCondition_167 := by
  intro G G' hG hLogBound_36 hcountImpl hvalImpl g F _ _ τ T p A B hF hT hp hpT hpg hAn hNatDegreeLeN_3 hA hB hAB z hz hL
  have hRLeG : ∀ ρ ∈ univImage_4 τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    · exact hpg i
    · rw [isFractionRingDivSurjective F τ]
      exact hpg i
  have hR : (univImage_4 τ p).card ≤ 40 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := p)
    have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  have hN : ((50 * (g + 1) + 3 * G (g + 40) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast addBound_504 hG g
  refine le_trans ?_ hN
  push_cast
  have hG₁ : (0 : ℝ) ≤ G (g + 40) := Nat.cast_nonneg _
  by_cases hLogLeR_2 : z ∈ univImage_4 τ p
  · linarith [hRLeG z hLogLeR_2]
  have hg₁ : (g : ℝ) ≤ (g + 40 : ℕ) := by exact_mod_cast (by omega : g ≤ g + 40)
  have hlowImpl := hLogBound_36 g F hF (g + 40) (univImage_4 τ p) (by omega) (by omega)
    (fun ρ hρ => (hRLeG ρ hρ).trans hg₁) z hLogLeR_2
  have hupImpl := hcountImpl (g + 40) F τ 20 p A B (by omega) (fun i => (hpg i).trans hg₁)
    (hA.mono (by omega)) (hB.mono (by omega)) hAB z (fun i => hT z hz (p i) (hpT i)) hLogLeR_2 hL
  have hLz := hvalImpl (g + 40) 10 F A B (by omega) hAn hNatDegreeLeN_3 (hA.mono (by omega))
    (hB.mono (by omega)) z (τ z)
  rw [isFractionRingDivSurjective F τ] at hupImpl hLz
  set R := univImage_4 τ p
  set E := R \ Finset.univ.image p
  have hsub : Finset.univ.image p ⊆ R := Finset.subset_union_left
  have hcard : (R.card : ℝ) = 20 + E.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hE : (E.card : ℝ) ≤ 40 := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hR
  have hdiff : ∑ i, ht (z - p i) ≤ ∑ _i : Fin 20, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun i _ => by
      linarith [finrankModCast F z (p i), hpg i, Real.log_two_lt_d9]
  have hAlgebraMapIdentity_79 : ∑ ρ ∈ E, ht (z - ρ) ≤ ∑ eqZeroOrEqSucc_2 ∈ E, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun ρ hρ => by
      linarith [finrankModCast F z ρ, hRLeG ρ (Finset.sdiff_subset hρ), Real.log_two_lt_d9]
  clear_value E R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff hAlgebraMapIdentity_79
  rw [hcard] at hlowImpl
  push_cast at hlowImpl hLz
  have hh := divNonnegHeight F z
  have hε : 1 / ((g : ℝ) + 40 + 1) * ht z ≤ 1 / 2 * ht z :=
    mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])) hh
  have naturalInProof_39 : (E.card : ℝ) * ((g : ℝ) + 1) ≤ 40 * ((g : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  linarith

end Corollaries.EffectiveNumberFieldBounds
