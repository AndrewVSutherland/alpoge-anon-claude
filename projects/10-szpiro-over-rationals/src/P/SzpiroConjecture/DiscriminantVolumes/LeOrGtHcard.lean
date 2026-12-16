module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

private theorem powBoundInProof_1915 {Z : ℝ} (hZImpl : 0 < Z) (hZ' : Z ≤ 6912) :
    1 / 5 ≤ Z ^ (-(1 : ℝ) / 6) := by
  have h : Z ^ ((1 : ℝ) / 6) ≤ 5 :=
    calc Z ^ ((1 : ℝ) / 6) ≤ ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow hZImpl.le (by norm_num; linarith) (by norm_num)
      _ = 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [neg_div, Real.rpow_neg hZImpl.le, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hZImpl _) h

private theorem maxNumEqOne (B : ℤ) : maxNumInProof_2 0 B = 1 := by
  simp [maxNumInProof_2, corollariesInProof_92]

private theorem fieldSimpEq {A : ℤ} (hA : A ≠ 0) : maxNumInProof_2 A 0 = 1728 := by
  have h : corollariesInProof_92 A 0 = 1728 := by
    rw [corollariesInProof_92, negCubicDiscr]
    push_cast
    field_simp
    ring
  rw [maxNumInProof_2, h]
  rfl

theorem leOrGtHcard : CardConditionCorollariesCondition := by
  intro C₁ C₂ hLogLeZ argumentInProof_14 hJImpl n X Z hX hZImpl S hS
  have hAlgebraMapEqBy_3 : 0 < Z := by linarith
  have hXZ : 0 ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by positivity
  simp only [corollariesInProof_78]
  push_cast
  rcases le_or_gt Z 6912 with hZs | locInProof_66
  · have hcard := argumentInProof_14 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    have hpowImpl : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have hPowBoundIdentity_28 := powBoundInProof_1915 hAlgebraMapEqBy_3 hZs
    have honeImpl : 1 ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by linarith
    calc (S.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := hcard
      _ ≤ C₂ n * (X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6))) := by
          gcongr
          exact hpowImpl.trans (le_mul_of_one_le_right (by positivity) honeImpl)
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₁ n)) hXZ]
  · have pairInProof_27 : ∀ q ∈ S, PrimeConditionCondition X (Z / 6912) q.1 q.2 := by
      intro q hq
      obtain ⟨hred, hD, hN, hj⟩ := hS q hq
      have hA : q.1 ≠ 0 := by
        intro h
        rw [h, maxNumEqOne] at hj
        push_cast at hj
        linarith
      have hB : q.2 ≠ 0 := by
        intro h
        rw [h, fieldSimpEq hA] at hj
        push_cast at hj
        linarith
      refine ⟨hred, hA, hB, hD, hN, ?_⟩
      rw [div_le_iff₀ (by norm_num)]
      calc Z ≤ maxNumInProof_2 q.1 q.2 := hj
        _ ≤ ((6912 * integralExistsLift q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast hJImpl q.1 q.2 hD
        _ = integralExistsLift q.1 q.2 * 6912 := by push_cast; ring
    have hcard :=
      hLogLeZ n X (Z / 6912) hX (by rw [le_div_iff₀ (by norm_num)]; linarith) S pairInProof_27
    have hPowBoundIdentity_28 := powBoundInProof_1915 (Z := 6912) (by norm_num) le_rfl
    have hInrEqElim : 0 ≤ Z ^ (-(1 : ℝ) / 6) := by positivity
    have hc : (Z / 6912) ^ (-(1 : ℝ) / 6) ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by
      rw [Real.div_rpow hAlgebraMapEqBy_3.le (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hPowBoundIdentity_28 hInrEqElim]
    calc (S.card : ℝ)
        ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (Z / 6912) ^ (-(1 : ℝ) / 6) := hcard
      _ ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6)) := by gcongr
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₂ n)) hXZ]

end Corollaries.ConductorCountBounds
