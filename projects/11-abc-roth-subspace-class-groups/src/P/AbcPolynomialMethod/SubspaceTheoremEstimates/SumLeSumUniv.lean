import P.AbcPolynomialMethod.SubspaceTheoremEstimates.OneBoundSumLeSum
section

namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
theorem sumLeMax {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ logLeNatAbs : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hlg : 0 ≤ logLeNatAbs) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * logLeNatAbs - (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) *
        logLeNatAbs) ≤
      max 0 (l * (((∑ i, univSup_8 r a i : ℕ) : ℝ) - 1) - s₃) * (univSup_6 r a : ℝ) * logLeNatAbs := by
  obtain ⟨-, hAddLeLog, -, hkA⟩ := oneBoundSumLeSum N r a hr
  have hCompletionIdentityEqUnfold : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hk0Impl : (0 : ℝ) ≤ univSup_6 r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, univSup_8 r a i : ℕ) : ℝ) - 1) - s₃) * (univSup_6 r a : ℝ) * logLeNatAbs :=
    mul_nonneg (mul_nonneg (le_max_left _ _) hk0Impl) hlg
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * logLeNatAbs - (l * ((N : ℝ) + 1) / r + s₃) * (0 * logLeNatAbs) = -(l * logLeNatAbs) := by ring
    rw [e0]
    linarith [mul_nonneg hl hlg]
  · have hUnivSupIdentity : (univSup_6 r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast hkA hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, univSup_8 r a i : ℕ) : ℝ)
    set k : ℝ := (univSup_6 r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * logLeNatAbs ≤ max 0 (l * (E - 1) - s₃) * k * logLeNatAbs :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hk0Impl) hlg
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * logLeNatAbs ≤ l * (k * (E - 1)) * logLeNatAbs :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAddLeLog hl) hlg
    have h3 : s₃ * k * logLeNatAbs ≤ s₃ * A * logLeNatAbs :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUnivSupIdentity hs) hlg
    have e1 : (l * (E - 1) - s₃) * k * logLeNatAbs = l * (k * (E - 1)) * logLeNatAbs - s₃ * k * logLeNatAbs := by ring
    have e2 : l * (A - 1) * logLeNatAbs - (l * ((N : ℝ) + 1) / r + s₃) * (A * logLeNatAbs) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * logLeNatAbs - s₃ * A * logLeNatAbs := by ring
    rw [e2]
    linarith

theorem sumLeSumUniv : ArithmeticRothCondition_14 := by
  intro N d r l s₃ Δ J ι _ a logLeNatAbs hr hl hs hΔ hJImpl hlg mulLeMulOfNonnegRight_10 hS
  have hCompletionIdentityEqUnfold : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    sumLeMax hr (a P) hl hs (hlg P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * logLeNatAbs P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * logLeNatAbs P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * logLeNatAbs P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * logLeNatAbs P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have hcSImpl := mul_le_mul_of_nonneg_left hS hc
  have hkeyImpl : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ hCompletionIdentityEqUnfold]
    nlinarith
  have hMulIdentity_181 : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right hkeyImpl hMulIdentity_181
  have e3Impl : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have e4 : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith

end ExplicitBounds.SubspaceTheorem
