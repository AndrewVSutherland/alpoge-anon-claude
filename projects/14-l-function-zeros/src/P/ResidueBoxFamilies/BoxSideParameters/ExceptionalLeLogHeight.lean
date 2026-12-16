module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.HDHNTheory

theorem exceptionalLeLogHeight {σ₀ : Type} [Fintype σ₀] [Nonempty σ₀] {r N' : ℕ} (ws weightInProof wf : σ₀ × Fin (r + 1) → ℝ)
    {h D X e ε inrInl C₆ L L₂ n m : ℝ} (hh : 0 ≤ h) (hN' : 1 ≤ (N' : ℝ)) (hX : 0 ≤ X) (hL : L ≤ L₂ + n)
    (hn : 1 ≤ n) (hm : m ≤ n) (he : 0 ≤ e) (residueEqZero_2 : e * n * L ^ 2 ≤ n ^ 2) (hε : 0 ≤ ε)
    (isNilpotentInProof_21 : ε * n * L ^ 2 ≤ n ^ 2) (isPreconnectedInProof_12 : inrInl ≤ h) (hValueNonneg_59 : 0 ≤ C₆)
    (hD : D ≤ h * (∑ α, wf α) * L + h * Fintype.card (σ₀ × Fin (r + 1)) * X)
    (hw : ∀ α, weightInProof α + ws α = wf α) (hs : ∀ α, 0 ≤ ws α ∧ ws α ≤ 2 * m) :
    (N' : ℝ) * ((D + inrInl) - h * (∑ α, weightInProof α) * L) +
        C₆ * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + (e + ε) * n * L ^ 2 + 1) ≤
      h * (∑ β : (σ₀ × Fin N') × Fin (r + 1), ws (β.1.1, β.2)) * L₂ +
        (4 * C₆ + 4) * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + n ^ 2) := by
  classical
  set c : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hc
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) = N' * c := by
    simp only [hc, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hsum : (∑ β : (σ₀ × Fin N') × Fin (r + 1), ws (β.1.1, β.2)) = N' * ∑ α, ws α := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (f := ws), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSumEqSumNonneg_3 : 0 ≤ ∑ α, ws α := Finset.sum_nonneg fun α _ => (hs α).1
  have hSumEqBy_15 : ∑ α, ws α ≤ c * (2 * n) := by
    calc ∑ α, ws α ≤ ∑ _α : σ₀ × Fin (r + 1), 2 * n :=
          Finset.sum_le_sum fun α _ => (hs α).2.trans (by linarith)
      _ = c * (2 * n) := by simp [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsplit : ∑ α, wf α = ∑ α, weightInProof α + ∑ α, ws α := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (hw α).symm
  have hc1 : 1 ≤ c := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hc]
    exact_mod_cast this
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hcnImpl : 1 ≤ c * n ^ 2 := by nlinarith
  have key1Impl : (D + inrInl) - h * (∑ α, weightInProof α) * L ≤
      h * (∑ α, ws α) * L₂ + h * c * X + 3 * (h * c * n ^ 2) := by
    have hD' : D ≤ h * (∑ α, weightInProof α) * L + h * (∑ α, ws α) * L + h * c * X := by
      rw [hsplit] at hD
      have e1 : h * (∑ α, weightInProof α + ∑ α, ws α) * L = h * (∑ α, weightInProof α) * L + h * (∑ α, ws α) * L := by ring
      linarith
    have a1 : h * (∑ α, ws α) * L ≤ h * (∑ α, ws α) * (L₂ + n) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hh hSumEqSumNonneg_3)
    have a2 : h * (∑ α, ws α) * n ≤ h * (c * (2 * n)) * n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSumEqBy_15 hh) (by linarith)
    have a3 : inrInl ≤ h * c * n ^ 2 := by
      have : h * 1 ≤ h * (c * n ^ 2) := mul_le_mul_of_nonneg_left hcnImpl hh
      linarith [show h * c * n ^ 2 = h * (c * n ^ 2) by ring]
    have e2 : h * (∑ α, ws α) * (L₂ + n) = h * (∑ α, ws α) * L₂ + h * (∑ α, ws α) * n := by ring
    have e3Impl : h * (c * (2 * n)) * n = 2 * (h * c * n ^ 2) := by ring
    linarith
  have hC0Impl : 0 ≤ C₆ * h * c * N' :=
    mul_nonneg (mul_nonneg (mul_nonneg hValueNonneg_59 hh) (by linarith)) (by linarith)
  have key2Impl : C₆ * h * c * N' * (n ^ 2 + (e + ε) * n * L ^ 2 + 1) ≤ C₆ * h * c * N' * (4 * n ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hC0Impl
    have : (e + ε) * n * L ^ 2 = e * n * L ^ 2 + ε * n * L ^ 2 := by ring
    linarith
  have inlInr : (0 : ℝ) ≤ N' := by linarith
  have k1Impl := mul_le_mul_of_nonneg_left key1Impl inlInr
  have hf : 0 ≤ (N' : ℝ) * (h * c) * ((4 * C₆ + 3) * X + n ^ 2) :=
    mul_nonneg (mul_nonneg inlInr (mul_nonneg hh (by linarith))) (by positivity)
  rw [hsum, hcard]
  nlinarith [k1Impl, key2Impl, hf]

end ArtinLSeries.RampProfiles.HDHNTheory
