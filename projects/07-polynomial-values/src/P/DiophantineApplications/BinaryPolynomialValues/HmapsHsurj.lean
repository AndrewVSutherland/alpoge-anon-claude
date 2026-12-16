module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

namespace Arithmetic.Deduction.BinaryValues

namespace MemIooHmapsTheory

theorem mapNegNegMemEq (f : BinaryPolynomial) (z : ℤ × ℤ) : val (-f) z = -val f z := by
  simp [val, ev]

theorem toNatInProof_15 {f : BinaryPolynomial} {S : Set (ℚ × ℚ)} (h : IsHomogeneousEvalCondition_2 f S) : IsHomogeneousEvalCondition_2 (-f) S := by
  obtain ⟨H, δ, C, hH, hδ, hb⟩ := h
  refine ⟨H, δ, C, hH, hδ, fun N hN T hT => hb N hN T fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT z hz
  exact ⟨h1, h2, by simpa [mapNegNegMemEq] using h3⟩

end MemIooHmapsTheory

open MemIooHmapsTheory in
theorem hmapsHsurj : EvalConditionNoIntPairingCondition := by
  intro hW hAnalyticAtLeMax hNCImpl hbelowInProof hqcImpl hAddOrderOfEqN hFLeM_2 f hf
  obtain ⟨hmaps, hinj, hsurj⟩ := hf
  have hInj : Function.Injective (val f) := fun a b h => hinj (Set.mem_univ a) (Set.mem_univ b) h
  have hpre : ∀ m : ℤ, ∃ z, val f z = m := fun m => by
    obtain ⟨z, -, hz⟩ := hsurj ⟨m, rfl⟩
    exact ⟨z, hz⟩
  rcases hW f with hS | hL | hT | ⟨hQ, -⟩
  · obtain ⟨L, n₀, hL⟩ := hAnalyticAtLeMax f Set.univ (Or.inr rfl) hS fun n => by
      obtain ⟨z, hz⟩ := hpre n
      exact ⟨z, Set.mem_univ _, by simpa using hz⟩
    obtain ⟨L', n₁, hL'⟩ := hAnalyticAtLeMax (-f) Set.univ (Or.inr rfl) (toNatInProof_15 hS) fun n => by
      obtain ⟨z, hz⟩ := hpre (-n)
      exact ⟨z, Set.mem_univ _, by simp [mapNegNegMemEq, hz]⟩
    choose pt hptImpl using hpre
    obtain ⟨x, y, hxy⟩ := hNCImpl (L ∪ L' ∪ (Finset.Ioo (-(n₁ : ℤ)) n₀).image
      fun m => (Polynomial.C ((pt m).1 : ℚ), Polynomial.C ((pt m).2 : ℚ)))
    obtain ⟨m, hm⟩ := hmaps (Set.mem_univ ((x : ℤ), (y : ℤ)))
    by_cases h0 : (n₀ : ℤ) ≤ m
    · obtain ⟨l, hl, z, -, hz, hNormStrictBound⟩ := hL m.toNat (by omega)
      have e : ((m.toNat : ℕ) : ℚ) = m := by
        rw [show ((m.toNat : ℕ) : ℚ) = ((m.toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
      have hzmImpl : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst hzmImpl
      exact hxy l (by simp [hl]) _ (by simpa using hNormStrictBound)
    by_cases h1 : m ≤ -(n₁ : ℤ)
    · obtain ⟨l, hl, z, -, hz, hNormStrictBound⟩ := hL' (-m).toNat (by omega)
      have e : (((-m).toNat : ℕ) : ℚ) = -m := by
        rw [show (((-m).toNat : ℕ) : ℚ) = (((-m).toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [mapNegNegMemEq] at hz
      have hzmImpl : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst hzmImpl
      exact hxy l (by simp [hl]) _ (by simpa using hNormStrictBound)
    · have hp : pt m = ((x : ℤ), (y : ℤ)) := hInj (by rw [hptImpl, hm])
      refine hxy _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)) 0 ?_
      simp [hp]
  · exact hbelowInProof f Set.univ hL fun a _ b _ h => hInj h
  · obtain ⟨n, hn⟩ := hFLeM_2 f (hAddOrderOfEqN f hT)
    obtain ⟨z, hz⟩ := hpre n
    exact hn ⟨z, by simpa using hz⟩
  · exact hqcImpl f hQ hInj

end Arithmetic.Deduction.BinaryValues
