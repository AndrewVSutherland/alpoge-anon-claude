module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition2

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

private theorem xIdentity_185 {x y : ℝ} {a b c d e f : ℚ} (hdetImpl : a * d - b * c ≠ 0)
    (h₁ : (a : ℝ) * x + b * y = e) (h₂ : (c : ℝ) * x + d * y = f) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  have hdet' : (a : ℝ) * d - b * c ≠ 0 := by exact_mod_cast hdetImpl
  refine ⟨(e * d - b * f) / (a * d - b * c), (a * f - c * e) / (a * d - b * c), ?_, ?_⟩
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination d * h₁ - b * h₂
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination a * h₂ - c * h₁

private theorem xIdentity_170 {P : Fin 4 → ℚ × ℚ} {i j k : Fin 4}
    (hc : ((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0)
    {x y : ℝ} (h : ∀ l, ∃ t : ℚ, (x - (P l).1) ^ 2 + (y - (P l).2) ^ 2 = (t : ℝ) ^ 2) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  obtain ⟨tiImpl, hi⟩ := h i
  obtain ⟨tj, hj⟩ := h j
  obtain ⟨idealInProof_2, hk⟩ := h k
  refine xIdentity_185 (a := 2 * ((P j).1 - (P i).1)) (b := 2 * ((P j).2 - (P i).2))
    (c := 2 * ((P k).1 - (P i).1)) (d := 2 * ((P k).2 - (P i).2))
    (e := tiImpl ^ 2 - tj ^ 2 + (P j).1 ^ 2 + (P j).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (f := tiImpl ^ 2 - idealInProof_2 ^ 2 + (P k).1 ^ 2 + (P k).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (by contrapose! hc; linear_combination hc / 4) ?_ ?_
  · push_cast
    linear_combination hi - hj
  · push_cast
    linear_combination hi - hk

private theorem exceptionalInProof_13 {e : ℕ} {x y : ℚ} (h : Exceptional e ![x, y]) :
    Exceptional e ![(x : ℝ), (y : ℝ)] := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have hvImpl : ![(x : ℝ), (y : ℝ)] = algebraMap ℚ ℝ ∘ ![x, y] := by
    ext i; fin_cases i <;> simp
  rw [hvImpl, MvPolynomial.aeval_algebraMap_apply, hz, map_zero]

private def corollariesInProof_372 : Fin 4 → ℚ × ℚ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem xIdentityExceptional : CorollariesCondition_390 := by
  intro B hB
  have hR : InjectiveExceptionalCondition_2 B := by
    intro g P hP ⟨i, j, k, hc⟩ hg x y h
    obtain ⟨x₀, y₀, rfl, rfl⟩ := xIdentity_170 hc h
    refine exceptionalInProof_13 (hB g P hP hg x₀ y₀ fun l ↦ ?_)
    obtain ⟨t, ht⟩ := h l
    exact ⟨t, by exact_mod_cast ht⟩
  refine ⟨hR, fun x y h₀ h₁ h₂ h₃ ↦ hR 1 corollariesInProof_372 ?_ ⟨0, 1, 2, by simp [corollariesInProof_372]⟩
    ?_ x y fun i ↦ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [corollariesInProof_372]
  · intro i
    fin_cases i <;> simp [corollariesInProof_372, NaiveHeightLE]
  · fin_cases i <;> simpa [corollariesInProof_372]

end Corollaries.EffectiveNumberFieldBounds
