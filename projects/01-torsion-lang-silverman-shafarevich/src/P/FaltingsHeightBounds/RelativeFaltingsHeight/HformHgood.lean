module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

private theorem eNNRealPos {x : ENNReal} {t : ℂ} (ht : t ≠ 0) (hx : 0 < x)
    (hx' : x < ⊤) : 0 < (‖t‖₊ : ENNReal) ^ 2 * x ∧ (‖t‖₊ : ENNReal) ^ 2 * x < ⊤ := by
  have ht' : (‖t‖₊ : ENNReal) ≠ 0 := by simpa using ht
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 ht') hx.ne', ENNReal.mul_lt_top ?_ hx'⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem hformHgood_2 : ArithmeticAbelianHeightsCondition_215 := by
  intro filterInProof_55 reflInProof_16 argumentInProof_20 iSupConstZero_3 reflInProof_12 hclosedInProof_5 g
  obtain ⟨M₀, hOneBound_23, hENNReal⟩ := filterInProof_55 g
  refine ⟨M₀, hOneBound_23, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ m m' a ha hform hreg s
  obtain ⟨τ', σ, ε, hgood⟩ := hENNReal M hM hdvd τ hτ L i y hy hζ hdefImpl F ρ hρ s
  obtain ⟨hS, hε, hkerImpl, -, -, hsep⟩ := id hgood
  have h0 : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := by
    intro h
    apply reflInProof_12 g M hM L i τ hτ
    rw [← hρ]
    exact RingHom.mem_ker.2 h
  obtain ⟨c', hc'⟩ := iSupConstZero_3 g M hM L F ρ s τ' σ ε m' hS hε hkerImpl hsep hreg
  have hdm := reflInProof_16 g M hM L F ρ s τ' σ ε m m' (algebraMap L _ a) hS hε hkerImpl hform
  have hra := argumentInProof_20 g M L F ρ s τ' σ ε hS hε hkerImpl a
  have hm : ∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z = s a * c' := by
    filter_upwards [hdm, hra, hc'] with z h1 h2 h3
    rw [h1, h3, ← h2]
    rfl
  have e1 := hclosedInProof_5 g M hM L F ρ s τ' σ ε m' c' hgood h0 hc'
  have e2 := hclosedInProof_5 g M hM L F ρ s τ' σ ε m (s a * c') hgood h0 hm
  obtain ⟨hpos, hlt⟩ := hreg s
  rw [e1] at hpos hlt
  have hsa : s a ≠ 0 := (map_ne_zero s).2 ha
  rw [e2, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc]
  exact eNNRealPos hsa hpos hlt

end Arithmetic.AbelianHeights
