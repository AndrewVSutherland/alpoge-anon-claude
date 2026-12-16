module
public import P.GaloisPrimeEstimates.TentProfiles.MaxMin

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.FilterPrimesPrimesCondition

theorem lamPos_4 {lo lam : ℝ} (hlo : 0 < lo) (hlam : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  have hq : 0 < lam / lo := div_pos hlam hlo
  have hc : 0 < ⌈lam / lo⌉₊ := Nat.ceil_pos.mpr hq
  have hcR : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) := Nat.cast_pos.mpr hc
  have hMultiplicityEqBy : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hValueEqZero_15 : (k : ℝ) = (⌈lam / lo⌉₊ : ℝ) * m := by rw [hk]; push_cast; ring
  have hkInProof : (0 : ℝ) < k := by rw [hValueEqZero_15]; nlinarith
  have hle : lam / lo ≤ k := by
    rw [hValueEqZero_15]
    have := Nat.le_ceil (lam / lo)
    nlinarith
  refine ⟨div_pos hlam hkInProof, ?_⟩
  rw [div_le_iff₀ hkInProof]
  rw [div_le_iff₀ hlo] at hle
  linarith

theorem mulIdentity_336 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have h8Impl : 8 < 8 * hi / lo := by rw [lt_div_iff₀ hlo]; nlinarith
  have hk1Impl : (1 : ℝ) < k := by linarith
  have hkInProof : (0 : ℝ) < k := by linarith
  have hKNeIdeal : (k : ℝ) ≠ 0 := hkInProof.ne'
  have hinv : 1 / (k : ℝ) < 1 := by rw [div_lt_one hkInProof]; exact hk1Impl
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    positivity
  have zeroLeCardDistinct : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by
    field_simp
  have hsub : 8 * hi ≤ lo * (k - 1) := by
    have : 8 * hi / lo ≤ k - 1 := by linarith
    rw [div_le_iff₀ hlo] at this
    linarith
  refine ⟨ht, lt_mul_of_one_lt_left ht hk1Impl, ?_, ?_⟩
  · have hSubDistinct_6 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [zeroLeCardDistinct]
    have ht' : 2 * lo * (1 - 1 / (k : ℝ)) = 2 * lo * (k - 1) / k := by field_simp
    rw [ht']
    field_simp
  · rw [zeroLeCardDistinct]
    nlinarith

theorem mvPolynomialEqMin {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 0 < k) (μ : ℝ) :
    mvPolynomialInProof_4 (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have hKNeIdeal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold mvPolynomialInProof_4
  have : μ / (lam / k) = μ * k / lam := by field_simp
  rw [this]
  ring

end ZeroFreeHalfPlane.FilterPrimesPrimesCondition
