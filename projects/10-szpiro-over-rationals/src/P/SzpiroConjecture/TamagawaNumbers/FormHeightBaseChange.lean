module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma iffPadicIntNormLtOneIffDvd {k : ℤ} : (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]

private lemma valuationEqN_2 {x : ℤ_[p]} {n : ℕ} (hn : (p : ℤ_[p]) ^ n ∣ x)
    (hn' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn' (dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx] at hn hn'
  omega

private lemma xDivisibility_5 {x : ℤ_[p]} (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    (p : ℤ_[p]) ∣ x := by
  rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  exact h

private lemma isModelOfBaseChange (W : WeierstrassCurve ℤ) (C : VariableChange ℤ_[p]) :
    IsModelOf (C • W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]), ?_⟩
  have h : (W.baseChange ℚ).baseChange ℚ_[p] =
      (W.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp only [baseChange, map_map]
    congr 1
  rw [h, map_variableChange]
  rfl

theorem formHeightBaseChange : CorollariesCondition_419 := by
  intro baseChangeInProof_7 formHeightImpl hAdd W p _ hΔ hminImpl f hf
  obtain ⟨C, κ, hu, hκ⟩ := formHeightImpl W p hΔ hminImpl
  have hValueNeZero_15 : (C • W.baseChange ℤ_[p]).Δ = W.Δ := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have hMaxIdentity_2 : (C • W.baseChange ℤ_[p]).c₄ = W.c₄ := by
    simp [variableChange_c₄, hu, baseChange, map_c₄]
  have hE : ((W.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have hBaseChange_9 := baseChangeInProof_7 p _ hE _ κ (isModelOfBaseChange W C) hκ
  rw [← hf] at hBaseChange_9
  have hMvPolynomialIdentity_20 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ∣ W.Δ := by
    rw [hValueNeZero_15, iffPadicIntNormLtOneIffDvd]
  have hBaseChangeIff : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).c₄ ↔ (p : ℤ) ∣ W.c₄ := by
    rw [hMaxIdentity_2, iffPadicIntNormLtOneIffDvd]
  by_cases hI : ∃ n, κ = .typeI n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h₁, h₂, h₃⟩ := hκ
    have hvImpl := valuationEqN_2 h₁ h₂
    simp only [KodairaSymbol.componentCountImpl] at hBaseChange_9
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have integerInProof_22 : ¬ (p : ℤ) ∣ W.Δ := fun h ↦ h₂ (by simpa using hMvPolynomialIdentity_20.2 h)
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h integerInProof_22, fun h ↦ absurd h integerInProof_22⟩
    · have integerInProof_22 : (p : ℤ) ∣ W.Δ := hMvPolynomialIdentity_20.1 ((dvd_pow_self _ hn.ne').trans h₁)
      have hpc : ¬ (p : ℤ) ∣ W.c₄ := fun h ↦ h₃.resolve_left hn.ne' (hBaseChangeIff.2 h)
      exact ⟨fun h ↦ absurd integerInProof_22 h, fun _ _ ↦ by omega, fun _ h ↦ absurd h hpc⟩
  · push Not at hI
    have hBaseChangeDistinct_3 : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := by
      rw [hValueNeZero_15]
      exact_mod_cast hΔ
    obtain ⟨hc, hlo, hhi⟩ := hAdd p _ κ hBaseChangeDistinct_3 hκ hI
    have integerInProof_22 : (p : ℤ) ∣ W.Δ := hMvPolynomialIdentity_20.1 (xDivisibility_5 hBaseChangeDistinct_3 (by omega))
    exact ⟨fun h ↦ absurd integerInProof_22 h, fun _ h ↦ absurd (hBaseChangeIff.1 hc) h, fun _ _ ↦ by omega⟩

end Corollaries
