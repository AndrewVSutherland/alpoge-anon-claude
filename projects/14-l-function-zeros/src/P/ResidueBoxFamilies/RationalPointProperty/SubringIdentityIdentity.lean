module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.RampProfiles

theorem expAddOneLeExp {η β : ℝ} (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (hβ : β ≤ 1 / 20) {k : ℤ} (hk : ExpCondition_12 η β k) :
    ExpCondition_6 η k := by
  obtain ⟨h1, h2⟩ := hk
  have hm : 49 / 50 ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  have hp : Real.exp η * Real.exp (-η) = 1 := by
    rw [← Real.exp_add]
    simp
  have e1 : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB := Real.exp_pos η
  have hC := Real.exp_pos (k * η)
  refine ⟨?_, ?_⟩
  · have hA' : 133 / 100 ≤ Real.exp ((k + 1) * η) := by linarith
    have := mul_le_mul hA' hm (by norm_num) (Real.exp_pos _).le
    rw [e1]
    linarith
  · have hE : Real.exp η ≤ 50 / 49 := by nlinarith
    have hC' : Real.exp (k * η) ≤ 147 / 100 := by linarith
    have := mul_le_mul hC' hE hB.le (by norm_num)
    rw [e2]
    linarith

theorem addBound_367 {η : ℝ} {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) (k : ℤ) :
    (matrixInProof_128 η m i j k : ℝ) ≤ m * ((matrixInProof_128 η m i j k : ℝ) - matrixInProof_128 η m i (j + 1) k) := by
  unfold matrixInProof_128 RampProfiles.subringIdentity
  split_ifs with hk
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    have e1 : ((i : ℝ) + ((j + 1 : ℕ) : ℝ)) / m = ((i : ℝ) + j) / m + 1 / m := by
      push_cast
      ring
    rw [e1]
    set t := ((i : ℝ) + j) / m with ht
    have ht0Impl : 0 ≤ t := div_nonneg (by positivity) hm0.le
    have hu : (m : ℝ) * (1 / m) = 1 := by field_simp
    have hu0 : 0 < 1 / (m : ℝ) := by positivity
    rcases le_total (1 - t) 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith)]
      simp
    · rcases le_total (1 - (t + 1 / m)) 0 with h2 | h2
      · rw [max_eq_left h1, max_eq_right h2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm') h1]
      · rw [max_eq_left h1, max_eq_left h2,
          show 1 - t - (1 - (t + 1 / (m : ℝ))) = 1 / m by ring, hu]
        linarith
  · simp

theorem unfoldExpLtExpLe {η : ℝ} (hη : 0 < η) (k₀ : ℤ) (m i j : ℕ) (k : ℤ) :
    matrixInProof_128 η m i j k ≤ logbPrimeSmul m η k₀ i j k := by
  unfold matrixInProof_128
  split_ifs with hk
  · obtain ⟨h1, h2⟩ := hk
    have hk0Impl : 0 ≤ k := by
      have hpos : 0 < (k : ℝ) * η := by
        rw [← Real.exp_lt_exp, Real.exp_zero]
        linarith
      have : (0 : ℝ) ≤ k := by
        by_contra hc
        push_neg at hc
        nlinarith
      exact_mod_cast this
    have hlt : k < ⌈Real.log 2 / η⌉ := by
      have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
      have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
      have h5 := Int.le_ceil (Real.log 2 / η)
      have h6Impl : ((k + 1 : ℤ) : ℝ) < (⌈Real.log 2 / η⌉ : ℝ) := by
        push_cast
        linarith
      have h7 : k + 1 < ⌈Real.log 2 / η⌉ := by exact_mod_cast h6Impl
      omega
    unfold RampProfiles.logbPrimeSmul
    rw [if_pos ⟨hk0Impl, hlt⟩]
  · exact zero_le

theorem matrixEqZero_98 {η : ℝ} {k : ℤ} (hk : ¬ ExpCondition_6 η k) (m i j : ℕ) : matrixInProof_128 η m i j k = 0 := by
  simp [matrixInProof_128, hk]

theorem subringIdentityIdentity_23 {η : ℝ} {k : ℤ} (hk : ExpCondition_6 η k) (m i j : ℕ) : matrixInProof_128 η m i j k = subringIdentity m i j k := by
  simp [matrixInProof_128, hk]

end ArtinLSeries.Base
