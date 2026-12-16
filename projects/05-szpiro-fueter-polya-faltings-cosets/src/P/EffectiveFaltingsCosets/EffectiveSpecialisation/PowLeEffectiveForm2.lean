module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.MvPowerSeriesPderivTheory

private theorem powLeEffectiveForm_6 {m : ℕ} (hm : 1 ≤ m) : (m + 2) ^ 6 ≤ EffectiveFormImpl.effectiveForm m := by
  unfold EffectiveFormImpl.effectiveForm
  apply Nat.pow_le_pow_right (by omega)
  calc 6 ≤ 3 ^ 3 := by norm_num
    _ ≤ (m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem powLeEffectiveForm_4 {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    n * (2 * m + 4 * (m + 1) ^ 2 + n) ≤ EffectiveFormImpl.effectiveForm m := by
  calc n * (2 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (2 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 6 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
        Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
    _ ≤ EffectiveFormImpl.effectiveForm m := powLeEffectiveForm_6 hm

theorem powLeEffectiveForm_3 {m n c : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) (hc : c ≤ m) :
    c * (n * (2 * m + 4 * (m + 1) ^ 2 + n) + (n + 2 * (n * (2 * m + 4 * (m + 1) ^ 2 + n)) +
      2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + c) ≤ EffectiveFormImpl.effectiveForm m := by
  calc c * (n * (2 * m + 4 * (m + 1) ^ 2 + n) + (n + 2 * (n * (2 * m + 4 * (m + 1) ^ 2 + n)) +
        2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + c)
      ≤ m * (m * (2 * m + 4 * (m + 1) ^ 2 + m) + (m + 2 * (m * (2 * m + 4 * (m + 1) ^ 2 + m)) +
        2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + m) := by gcongr
    _ ≤ (m + 2) ^ 6 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
        Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
    _ ≤ EffectiveFormImpl.effectiveForm m := powLeEffectiveForm_6 hm

end Corollaries.GeneratedCotangent.MvPowerSeriesPderivTheory
