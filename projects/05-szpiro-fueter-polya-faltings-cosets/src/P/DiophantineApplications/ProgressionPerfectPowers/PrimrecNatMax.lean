module
public import P.DiophantineApplications.ProgressionPerfectPowers.PrimrecHTcard
public import P.DiophantineApplications.ProgressionPerfectPowers.CentralBinomFactorial
public import P.DiophantineApplications.ProgressionPerfectPowers.KStrictBound2

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

def maxInProof_75 (c : ℕ) : ℕ := max (maxInProof_63 c) (max maxInProof_64 64)

theorem monotoneMax_2 : Monotone maxInProof_75 :=
  fun _ _ hab => max_le_max (monotoneMax hab) le_rfl

theorem primrecMax_2 : Primrec maxInProof_75 :=
  Primrec.nat_max.comp primrecMax_3 (Primrec.const _)

theorem kLtMax {K : ℕ → ℕ → ℕ → ℕ} (hK : CastRingHomSeparableCondition_6 K) {n d k y l : ℕ}
    (h : IsPerfectPowerProgression n d k y l) : k < maxInProof_75 (K 30 (600 ^ 30) 1) := by
  by_contra hk
  rw [not_lt] at hk
  have hH := mulLtPow_3 hK h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with realInProof_36 | realInProof_36
  · obtain rfl : l = 2 := by omega
    have h2 := kLtMax_2        hn hd hnd hy hH
    have : maxInProof_64 ≤          k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := kStrictBound_5 ⟨hn, hd, hnd, hl, hy⟩ realInProof_36 hH
    have : 64 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end Corollaries
