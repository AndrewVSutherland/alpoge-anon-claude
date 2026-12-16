module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic.Roth.Subspace

private theorem valueEqZero_1203 {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hf : ZerosPeriodicFrom f L B) {k : ℕ} (hk : f k = 0) : ∃ k' ≤ B + L, f k' = 0 := by
  by_cases hkle : k ≤ B + L
  · exact ⟨k, hkle, hk⟩
  · have hmodImpl := Nat.mod_lt (k - (B + 1)) hL
    refine ⟨B + 1 + (k - (B + 1)) % L, by omega, ?_⟩
    refine (hf _ _ (by omega) (by omega) ?_).2 hk
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : B + 1 ≤ k)]

theorem arithmeticRoth_97 : SkolemZerosPeriodicSkolemBound := by
  intro P B hper N M c u0 hc hu ⟨k, hk⟩
  obtain ⟨hP, hZImpl⟩ := hper N M c u0 hc hu
  exact valueEqZero_1203 hP hZImpl hk

end Arithmetic.Roth.Subspace
