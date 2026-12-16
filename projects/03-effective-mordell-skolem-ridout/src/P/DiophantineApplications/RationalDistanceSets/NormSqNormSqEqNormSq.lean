module
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition

public section

noncomputable section

namespace Corollaries

open Complex

private lemma addIdentity_688 {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) : u.re = ((1 + q₁ - q₂) / 2 : ℚ) := by
  rw [normSq_apply] at h₁ h₂
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h₂
  push_cast
  linarith

private lemma powIdentity_1082 {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) :
    u.im ^ 2 = ((q₁ - ((1 + q₁ - q₂) / 2) ^ 2 : ℚ) : ℝ) := by
  have hreImpl := addIdentity_688 h₁ h₂
  rw [normSq_apply] at h₁
  push_cast at hreImpl ⊢
  linear_combination h₁ - (u.re + (1 + q₁ - q₂) / 2) * hreImpl

private lemma sumIdentity_434 {T : Set ℂ}
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∃ q : ℚ, normSq (u - v) = q) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    {w₀ : ℂ} (hw₀ : w₀ ∈ T) (himImpl : w₀.im ≠ 0) {u : ℂ} (hu : u ∈ T) :
    ∃ s t : ℚ, u = s + t * (w₀.im * I) := by
  obtain ⟨q₁, hq₁⟩ := hT u hu 0 h0
  obtain ⟨q₂, hq₂⟩ := hT u hu 1 h1
  obtain ⟨q₃, hValueNonneg_42⟩ := hT w₀ hw₀ 0 h0
  obtain ⟨hEqInProof_50, hDvdPowSelfIdentity_2⟩ := hT w₀ hw₀ 1 h1
  obtain ⟨hNormSq_3, hNormSq_2⟩ := hT u hu w₀ hw₀
  rw [sub_zero] at hq₁ hValueNonneg_42
  have hAddIdentityIdentity_11 := addIdentity_688 hq₁ hq₂
  have hAddIdentityIdentity_10 := addIdentity_688 hValueNonneg_42 hDvdPowSelfIdentity_2
  have hsq := powIdentity_1082 hValueNonneg_42 hDvdPowSelfIdentity_2
  set s : ℚ := (1 + q₁ - q₂) / 2
  set s₀ : ℚ := (1 + q₃ - hEqInProof_50) / 2
  have hprodImpl : (((q₁ + q₃ - hNormSq_3) / 2 - s * s₀ : ℚ) : ℝ) = u.im * w₀.im := by
    rw [normSq_apply] at hq₁ hValueNonneg_42 hNormSq_2
    simp only [sub_re, sub_im] at hNormSq_2
    push_cast
    rw [← hAddIdentityIdentity_11, ← hAddIdentityIdentity_10]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((q₁ + q₃ - hNormSq_3) / 2 - s * s₀) / (q₃ - s₀ ^ 2) :=
    ⟨_, rfl⟩
  have ht' : (t : ℝ) * w₀.im = u.im := by
    rw [ht, Rat.cast_div, ← hsq, hprodImpl]
    field_simp
  refine ⟨s, t, Complex.ext ?_ ?_⟩
  · simp [hAddIdentityIdentity_11]
  · simpa using ht'.symm

theorem normSqNormSqEqNormSq : SqrtConditionCondition := by
  rintro S hS h0 h1 ⟨w, hw, himImpl⟩
  have hT : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, normSq (u - v) = q := by
    intro u hu v hvImpl
    obtain ⟨t, ht⟩ := hS u hu v hvImpl
    exact ⟨t ^ 2, by rw [normSq_eq_norm_sq, ht]; push_cast; rfl⟩
  obtain ⟨q₃, hValueNonneg_42⟩ := hT w hw 0 h0
  obtain ⟨hEqInProof_50, hDvdPowSelfIdentity_2⟩ := hT w hw 1 h1
  rw [sub_zero] at hValueNonneg_42
  set k : ℚ := q₃ - ((1 + q₃ - hEqInProof_50) / 2) ^ 2
  have hsq : w.im ^ 2 = k := powIdentity_1082 hValueNonneg_42 hDvdPowSelfIdentity_2
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hsq ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 himImpl).symm
    exact_mod_cast this
  have habs : |w.im| = √k := by rw [← Real.sqrt_sq_eq_abs, hsq]
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, w.im = ε * √k := by
    rcases abs_choice w.im with h | h
    · exact ⟨1, by rw [← habs, h]; simp⟩
    · exact ⟨-1, by rw [← habs, h]; simp⟩
  refine ⟨k, hk, fun z hz ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := sumIdentity_434 hT h0 h1 hw himImpl hz
  exact ⟨s, t * ε, by rw [hst, hε]; push_cast; ring⟩

end Corollaries
