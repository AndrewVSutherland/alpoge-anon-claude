module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

@[expose] public section

namespace Corollaries

private lemma powBoundInProof_1815 (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma powIdentity_923 (x : ℝ) :
    x ^ (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = x ^ (7 : ℕ) := by
  rw [← Real.rpow_natCast]
  norm_num

private lemma maxBound_99 (K : ℕ → ℕ) (leMaxRight : WeierstrassCurveIsGloballyMinimal_6 (maxSzpiroIndex K))
    {X : ℕ} {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hminImpl : IsGloballyMinimal W)
    (hX : corollariesInProof_3 W ≤ X) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| ≤ (corollariesInProof_53 K X : ℤ) := by
  have h := leMaxRight 0 W hΔ hminImpl
  rw [powIdentity_923] at h
  have hN : (corollariesInProof_3 W : ℝ) ^ 7 ≤ (X : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) 7
  have h' : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      ((corollariesInProof_53 K X : ℕ) : ℝ) := by
    rw [corollariesInProof_53, Nat.cast_mul, Nat.cast_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
  exact_mod_cast h'

theorem leTransCastAbs : CorollariesCondition_76 := by
  intro leMaxRight
  refine ⟨fun K hK m W hΔ hminImpl => ?_, fun K hK X W hΔ hminImpl hX => ?_⟩
  · refine le_trans ?_ (leMaxRight K hK m W hΔ hminImpl)
    rw [← Int.cast_abs]
    exact_mod_cast le_max_right _ _
  · have hB := maxBound_99 K (leMaxRight K hK) hΔ hminImpl hX
    refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.cast_le (α := ℤ)).mp <;> rw [Int.natCast_natAbs]
    · exact (powBoundInProof_1815 W.c₄ three_ne_zero).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
    · refine (powBoundInProof_1815 W.c₆ two_ne_zero).trans ?_
      rw [sq_abs]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hB)
    · exact (le_max_right _ _).trans hB

end Corollaries
