module
public import P.EllipticGaloisImages.LargeImageFrames.PeriodPair

@[expose] public section

namespace Corollaries

open UpperHalfPlane

theorem periodPairLinearEquivEq {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) :
    L.G n = L'.G n := by
  rw [PeriodPair.G, PeriodPair.G, h]

private theorem valueNeZero_226 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem valueNeZero_182 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

private theorem valueNeZero_674 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro himImpl
  set z := L.ω₂ / L.ω₁ with hz
  have h1 := valueNeZero_226 L
  have hzr : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [himImpl]
  have h2 : L.ω₂ = (z.re : ℂ) * L.ω₁ := by
    rw [← hzr, hz, div_mul_cancel₀ _ h1]
  have h3 : z.re • L.ω₁ + (-1 : ℝ) • L.ω₂ = 0 := by
    rw [h2, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have := (LinearIndependent.pair_iff.1 L.indep) _ _ h3
  norm_num at this

theorem latticeIdentity_5 (L : PeriodPair) :
    ∃ (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0), L.lattice = (periodPair_10 τ μ hμ).lattice := by
  have h1 := valueNeZero_226 L
  have h2 := valueNeZero_182 L
  rcases lt_or_gt_of_ne (valueNeZero_674 L) with himImpl | himImpl
  · have hOneBound_46 : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im, neg_div]
      exact neg_pos.2 (div_neg_of_neg_of_pos himImpl (Complex.normSq_pos.2 (div_ne_zero h2 h1)))
    refine ⟨UpperHalfPlane.mk (L.ω₁ / L.ω₂) hOneBound_46, L.ω₂, h2, ?_⟩
    simp only [PeriodPair.lattice, periodPair_10, mul_div_cancel₀ _ h2,
      Set.pair_comm L.ω₁ L.ω₂]
  · refine ⟨UpperHalfPlane.mk (L.ω₂ / L.ω₁) himImpl, L.ω₁, h1, ?_⟩
    simp only [PeriodPair.lattice, periodPair_10, mul_div_cancel₀ _ h1]

end Corollaries
