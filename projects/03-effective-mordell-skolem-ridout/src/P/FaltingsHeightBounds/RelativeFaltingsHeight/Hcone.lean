module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

theorem hconeInProof : ArithmeticAbelianHeightsCondition_353 := by
  intro filterInProof_55 hMul argumentInProof_20 iSupConstZero_3 reflInProof_12 hclosedInProof_5 g
  obtain ⟨M₀, hOneBound_23, hHcone_8⟩ := filterInProof_55 g
  refine ⟨M₀, hOneBound_23, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hcone m m' hreg hValuationIff s
  obtain ⟨τ', σ, ε, hp⟩ := hHcone_8 M hM hdvd τ hτ L i y hy hζ hdefImpl F ρ hcone s
  obtain ⟨hτ', hε, hkerImpl, -, -, hsep⟩ := id hp
  have hClosedBallMembership : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := by
    intro h
    apply reflInProof_12 g M hM L i τ hτ
    unfold RingHomKerCondition at hcone
    rw [← hcone]
    exact RingHom.mem_ker.mpr h
  obtain ⟨c', hc'⟩ := iSupConstZero_3 g M hM L F ρ s τ' σ ε m' hτ' hε hkerImpl hsep hreg
  have hform : m.natDegreeIdentity = (1 : intermediateFieldInProof_4 hM ρ) • m'.natDegreeIdentity := by
    rw [one_smul]
    exact hValuationIff
  have hd := hMul g M hM L F ρ s τ' σ ε m m' 1 hτ' hε hkerImpl hform
  have h1 := argumentInProof_20 g M L F ρ s τ' σ ε hτ' hε hkerImpl 1
  have hc : ∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z = c' := by
    filter_upwards [hd, h1, hc'] with z hz hSubDistinct hcz
    have honeImpl : ((1 : intermediateFieldInProof_4 hM ρ) : F) = algebraMap L F 1 := by simp
    rw [hz, hcz, honeImpl, hSubDistinct, map_one, one_mul]
  rw [hclosedInProof_5 g M hM L F ρ s τ' σ ε m c' hp hClosedBallMembership hc, hclosedInProof_5 g M hM L F ρ s τ' σ ε m' c' hp hClosedBallMembership hc']

end Arithmetic.AbelianHeights
