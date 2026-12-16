module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionExpConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairIndepTheory

open Real

private lemma expLeOne_4 {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (n j : ℕ) :
    ‖(r : ℂ) * Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ ≤ 1 := by
  have h : ‖Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * Complex.I * (j : ℕ) / n : ℂ).re = 0 := by
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  linarith

theorem posLeTrans : CorollariesCondition_176 := by
  intro argumentInProof_25 hquotInProof Φ Y M ε r n₁ n₂ hn₁ hY hn₂ hr0 hr divRe divRe_2 hdescInProof_3 hpreimageSub_4 t s ht hs
  have hPosIdentity_19 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁.pos
  have htY : |t.im| ≤ Y := by
    refine ht.trans (le_trans ?_ hY)
    rw [div_le_one (by linarith)]
    exact hPosIdentity_19
  refine hquotInProof (Φ t) r M _ n₂ hn₂ hr0 hr (divRe_2 t htY) (fun s hs => (hdescInProof_3 t s htY hs).2) ?_ s hs
  intro j hj
  have hsj := expLeOne_4 hr0 hr n₂ j
  exact argumentInProof_25 (fun t => Φ t _) Y M ε n₁ hn₁ hY (divRe _ hsj) (fun t ht => hdescInProof_3 t _ ht hsj)
    (fun i hi => hpreimageSub_4 i hi j hj) t ht

end Corollaries.EllipticTranscendence.PeriodPairIndepTheory
