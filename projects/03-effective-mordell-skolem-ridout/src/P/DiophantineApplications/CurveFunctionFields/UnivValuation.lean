module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition6

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields

namespace ValuationSubringValuationCondition_11

variable {K : Type} [Field K]

theorem valuationStrictBound_13 {A B : ValuationSubring K} (hAB : ¬ A ≤ B) (hBA : ¬ B ≤ A) :
    ∃ w : K, A.valuation w < 1 ∧ 1 < B.valuation w := by
  obtain ⟨p, hCoeffMemComap, hpB⟩ := Set.not_subset.1 hAB
  obtain ⟨q, coeffInProof_55, hqA⟩ := Set.not_subset.1 hBA
  have hValuationEqValuationLeOneIff_3 : A.valuation p ≤ 1 := (A.valuation_le_one_iff p).2 hCoeffMemComap
  have hValuationEqLtOfNotGe_2 : 1 < B.valuation p := lt_of_not_ge fun h => hpB ((B.valuation_le_one_iff p).1 h)
  have hValuationEqLtOfNotGe : 1 < A.valuation q := lt_of_not_ge fun h => hqA ((A.valuation_le_one_iff q).1 h)
  have hValuationEqValuationLeOneIff_2 : B.valuation q ≤ 1 := (B.valuation_le_one_iff q).2 coeffInProof_55
  have hq0Impl : q ≠ 0 := by rintro rfl; exact hqA A.zero_mem
  refine ⟨p * q⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hValuationEqValuationLeOneIff_3) (inv_lt_one_of_one_lt₀ hValuationEqLtOfNotGe)
  · rw [map_mul, map_inv₀]
    have hConstantCoeffEqZero_2 : B.valuation q ≠ 0 := (Valuation.ne_zero_iff _).2 hq0Impl
    exact lt_of_lt_of_le hValuationEqLtOfNotGe_2 (le_mul_of_one_le_right' (one_le_inv₀ (zero_lt_iff.2 hConstantCoeffEqZero_2) |>.2 hValuationEqValuationLeOneIff_2))


theorem mEqN_7 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀}
    {z w : K} (h : 1 < v z ∨ 1 < v w) {m n : ℕ} (hm : v (z + w ^ m) ≤ 1) (hn : v (z + w ^ n) ≤ 1) : m = n := by
  rcases le_or_gt (v w) 1 with hw | hw
  · have hz : 1 < v z := h.resolve_right (not_lt.2 hw)
    have hlt : v (w ^ m) < v z := by
      rw [map_pow]; exact lt_of_le_of_lt (pow_le_one₀ zero_le hw) hz
    rw [Valuation.map_add_eq_of_lt_left _ hlt] at hm
    exact absurd hm (not_le.2 hz)
  · have key : ∀ {a b : ℕ}, a < b → v (z + w ^ a) ≤ 1 → v (z + w ^ b) ≤ 1 → False := by
      intro a b hab ha hb
      have hlt : v (w ^ a) < v (w ^ b) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_right₀ hw hab
      have h1 : v (w ^ b - w ^ a) = v w ^ b := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow]
      have h2 : v (w ^ b - w ^ a) ≤ 1 := by
        have : w ^ b - w ^ a = (z + w ^ b) - (z + w ^ a) := by ring
        rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le hb ha)
      rw [h1] at h2
      exact absurd h2 (not_le.2 (one_lt_pow₀ hw (by omega)))
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · exact (key hmn hm hn).elim
    · exact hmn
    · exact (key hmn hn hm).elim

theorem oneLtValuation_4 {r : ℕ} (O : Fin r → ValuationSubring K)
    (hO : ∀ i j, i ≠ j → ¬ O i ≤ O j) (i : Fin r) (s : Finset (Fin r)) :
    ∃ y : K, (O i).valuation y < 1 ∧ ∀ j ∈ s, j ≠ i → 1 < (O j).valuation y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert k s hk ih =>
    obtain ⟨z, hzi, hz⟩ := ih
    by_cases hki : k = i
    · refine ⟨z, hzi, fun j hj hji => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hki hji
      · exact hz j hj hji
    obtain ⟨w, hwi, hwk⟩ := valuationStrictBound_13 (hO i k (Ne.symm hki)) (hO k i hki)
    have hsum : ∀ m : ℕ, (O i).valuation (z + w ^ (m + 1)) < 1 := fun m =>
      Valuation.map_add_lt _ hzi (by rw [map_pow]; exact pow_lt_one₀ zero_le hwi (by omega))
    by_contra hNeInProof
    push Not at hNeInProof
    have hUnivGtGood : ∀ m : Fin (r + 1), ∃ j : Fin r,
        j ∈ insert k s ∧ j ≠ i ∧ (O j).valuation (z + w ^ (m.val + 1)) ≤ 1 := fun m => by
      obtain ⟨j, hj, hji, hle⟩ := hNeInProof _ (hsum m.val)
      exact ⟨j, hj, hji, hle⟩
    choose f hf using hUnivGtGood
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have ha := hf a
    have hb := hf b
    rw [hfab] at ha
    have aMemB : 1 < (O (f b)).valuation z ∨ 1 < (O (f b)).valuation w := by
      rcases Finset.mem_insert.1 hb.1 with h | h
      · exact Or.inr (h ▸ hwk)
      · exact Or.inl (hz _ h hb.2.1)
    have := mEqN_7 aMemB ha.2.2 hb.2.2
    exact hab (Fin.ext (by omega))

end ValuationSubringValuationCondition_11

theorem univValuation : ValuationSubringValuationCondition_11 := by
  intro K _ r O hO i
  obtain ⟨y, hyi, hy⟩ := ValuationSubringValuationCondition_11.oneLtValuation_4 O hO i Finset.univ
  have h1 : (O i).valuation (1 + y) = 1 := Valuation.map_one_add_of_lt _ hyi
  have hNeInProof : 1 + y ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  refine ⟨(1 + y)⁻¹, ?_, fun j hj => ?_⟩
  · have : (1 + y)⁻¹ - 1 = -y * (1 + y)⁻¹ := by field_simp; ring
    rw [this, map_mul, map_inv₀, h1, inv_one, mul_one, Valuation.map_neg]
    exact hyi
  · have hyjImpl := hy j (Finset.mem_univ j) hj
    have h2 : (O j).valuation (1 + y) = (O j).valuation y :=
      Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hyjImpl)
    rw [map_inv₀, h2]
    exact inv_lt_one_of_one_lt₀ hyjImpl


end Arithmetic.CurveFunctionFields
