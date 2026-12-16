module
public import P.DiophantineApplications.ProgressionPerfectPowers.MulLtPow
public import P.DiophantineApplications.ProgressionPerfectPowers.KStrictBound3
public import P.DiophantineApplications.ProgressionPerfectPowers.KStrictBound

@[expose] public section

namespace Corollaries

theorem kStrictBound_4 (hF : CastRingHomSeparableCondition_10) :
    ∃ k₀ : ℕ, ∀ n d k y l : ℕ, IsPerfectPowerProgression n d k y l → k < k₀ := by
  obtain ⟨k₁, h₁⟩ := mulLtPow_2 hF
  obtain ⟨K₃, h₃⟩ := kStrictBound
  obtain ⟨K₂, h₂⟩ := kStrictBound_2
  refine ⟨max k₁ (max K₂ K₃), fun n d k y l h => ?_⟩
  by_contra hk
  rw [not_lt] at hk
  have hH := h₁ n d k y l h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with realInProof_36 | realInProof_36
  · obtain rfl : l = 2 := by omega
    have h2 := h₂ n d k y hn hd hnd hy hH
    have : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := h₃ n d k y l ⟨hn, hd, hnd, hl, hy⟩ realInProof_36 hH
    have : K₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end Corollaries
