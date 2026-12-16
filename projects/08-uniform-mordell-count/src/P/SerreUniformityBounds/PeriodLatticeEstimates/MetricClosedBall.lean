module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionExpConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairIndepTheory

open AbcStatement

namespace CorollariesCondition_137

private theorem valueNeZero_180 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private theorem valueNeZero_651 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private theorem mulIdentity_1270 (Λ : PeriodPair) (p : ℕ) [NeZero p] (a ζ : ℂ) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, a] : Fin 2 → ℂ) =
      corollariesInProof_170 Λ p (p * ζ / Λ.ω₁) (p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁) := by
  have h₁ := valueNeZero_180 Λ
  have h₂ := valueNeZero_651 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  funext i
  fin_cases i <;> simp [corollariesInProof_170] <;> field_simp

private theorem normBoundInProof_251 (Λ : PeriodPair) (p a : ℕ) (r : ℝ) (ζ : ℂ) (hred : SubmoduleInfinitePlaceLamNormLeData Λ)
    (h : p * (a + 1) * ‖ζ‖ ≤ r * ‖Λ.ω₁‖) :
    ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
      ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
  have h₁ : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (valueNeZero_180 Λ)
  have h₂ : ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ := hred.1
  have hz := norm_nonneg ζ
  have hA : ‖(p : ℂ) * ζ / Λ.ω₁‖ = p * ‖ζ‖ / ‖Λ.ω₁‖ := by simp
  have hB : ‖(p : ℂ) * a * ζ / Λ.ω₂‖ = p * a * ‖ζ‖ / ‖Λ.ω₂‖ := by simp
  have hB' : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₂‖ ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ :=
    div_le_div_of_nonneg_left (by positivity) h₁ h₂
  have hsum : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₁‖ + p * ‖ζ‖ / ‖Λ.ω₁‖ ≤ r := by
    rw [← add_div, div_le_iff₀ h₁]; nlinarith
  have hpa : (0 : ℝ) ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  have hp1 : (0 : ℝ) ≤ p * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  refine ⟨by rw [hA]; linarith, by rw [hB]; linarith, ?_⟩
  calc _ ≤ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ + ‖(p : ℂ) * ζ / Λ.ω₁‖ := norm_sub_le _ _
    _ ≤ r := by rw [hA, hB]; linarith

end CorollariesCondition_137

open CorollariesCondition_137 in
theorem metricClosedBall_3 : CorollariesCondition_137 := by
  intro hAn hNo arithmeticSubmoduleMatrix_87 p _ Λ c S S' Φ a k n r R E σ hp hred hn hR hσ hrn hr4 hValueEqZero_17 hS hΦ hidImpl
  set F : ℂ → ℂ := fun ζ => hermiteInProof_3 Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)])
    with hF
  have finsuppSingle_53 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R,
      ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
        ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    refine normBoundInProof_251 Λ p a r ζ hred (le_trans ?_ hValueEqZero_17)
    gcongr
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 R) := by
    intro ζ hζ
    obtain ⟨ht, hu, -⟩ := finsuppSingle_53 ζ hζ
    have valuationWithZero_4 : ∀ (i : Fin 2) (b : Fin 2 → ZMod p),
        (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ) i + elimCexp Λ b ∉
          Λ.lattice := by
      intro i b
      rw [mulIdentity_1270 Λ p]
      fin_cases i
      · simpa [corollariesInProof_170] using hNo p Λ 0 _ b hp hred (ht.trans hr4)
      · simpa [corollariesInProof_170] using hNo p Λ 1 _ b hp hred (hu.trans hr4)
    have hg : DifferentiableAt ℂ
        (fun ζ : ℂ => (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ)) ζ :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const _)
    exact ((hAn p Λ c _ valuationWithZero_4).differentiableAt.comp ζ hg).differentiableWithinAt
  have hbound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖F ζ‖ ≤ E / σ ^ 2 := by
    intro ζ hζ
    obtain ⟨ht, hu, hs⟩ := finsuppSingle_53 ζ hζ
    set t : ℂ := p * ζ / Λ.ω₁
    set s : ℂ := p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁
    have htsImpl : t + s = p * a * ζ / Λ.ω₂ := by ring
    have htrImpl : ‖t‖ ≤ r := ht
    have hNormIdentity_17 : ‖t + s‖ ≤ r := by rw [htsImpl]; exact hu
    have himImpl : |t.im| ≤ 1 / n := (Complex.abs_im_le_norm t).trans (htrImpl.trans hrn)
    have hvalImpl : Φ t s = S t * S' (t + s) * F ζ := by
      rw [hidImpl t s (htrImpl.trans hr4) (hNormIdentity_17.trans hr4), hF]
      simp only
      rw [mulIdentity_1270 Λ p]
    have hE := hΦ t s himImpl hs
    obtain ⟨hS₁, -⟩ := hS t htrImpl
    obtain ⟨-, hS₂⟩ := hS (t + s) hNormIdentity_17
    rw [hvalImpl, norm_mul, norm_mul] at hE
    rw [le_div_iff₀ (by positivity)]
    have hF0 := norm_nonneg (F ζ)
    calc ‖F ζ‖ * σ ^ 2 = σ * σ * ‖F ζ‖ := by ring
      _ ≤ ‖S t‖ * ‖S' (t + s)‖ * ‖F ζ‖ := by gcongr
      _ ≤ E := hE
  have hC := arithmeticSubmoduleMatrix_87 F R (E / σ ^ 2) k hR hdiff hbound
  show ‖iteratedDeriv k F 0‖ ≤ _
  calc _ ≤ _ := hC
    _ = k.factorial * E / (σ ^ 2 * R ^ k) := by ring

end Corollaries.EllipticTranscendence.PeriodPairIndepTheory
