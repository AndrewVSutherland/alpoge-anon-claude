module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private theorem twoCubicEqPow (W : WeierstrassCurve ℂ) (X : ℂ) :
    twoCubic W (X - W.b₂ / 12) = 4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216 := by
  simp only [twoCubic, c₄, c₆]
  ring

private theorem toAffineIffTwoCubic (W : WeierstrassCurve ℂ) (x y : ℂ) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = twoCubic W x := by
  rw [Affine.equation_iff]
  simp only [twoCubic, b₂, b₄, b₆]
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

private theorem linearCombinationCRelationEq_2 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : CorollariesCondition_2 W L) : corollariesInProof_11 L = W.Δ := by
  rw [corollariesInProof_11, hL.1, hL.2]
  linear_combination -W.c_relation / 1728

private theorem derivWeierstrassPEqTwoCubic {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : CorollariesCondition_2 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 = twoCubic W (weierstrassPInProof W L z) := by
  rw [L.derivWeierstrassP_sq z hz, weierstrassPInProof, twoCubicEqPow, hL.1, hL.2]

private theorem addEqDerivWeierstrassP (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    2 * derivWeierstrassPWeierstrassP W L z + W.a₁ * weierstrassPInProof W L z + W.a₃ = L.derivWeierstrassP z := by
  rw [derivWeierstrassPWeierstrassP]
  ring

theorem affineEquationIffNonsingularOf : CorollariesCondition_414 := by
  intro hF hH W L hL
  have hΔ : W.Δ ≠ 0 := linearCombinationCRelationEq_2 hL ▸ (hH L).1
  refine ⟨fun z hz ↦ ?_, fun x y h ↦ ?_⟩
  · rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, toAffineIffTwoCubic,
      addEqDerivWeierstrassP, derivWeierstrassPEqTwoCubic hL hz]
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  have hx : weierstrassPInProof W L z = x := by
    rw [weierstrassPInProof, hzx]
    ring
  have hsq : L.derivWeierstrassP z ^ 2 = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [derivWeierstrassPEqTwoCubic hL hz, hx, (toAffineIffTwoCubic W x y).1 h]
  obtain hz' | hz' := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  · refine ⟨z, hz, hx, ?_⟩
    rw [derivWeierstrassPWeierstrassP, hx, hz']
    ring
  · have hnx : weierstrassPInProof W L (-z) = x := by rw [weierstrassPInProof, L.weierstrassP_neg, ← weierstrassPInProof, hx]
    refine ⟨-z, by rwa [neg_mem_iff], hnx, ?_⟩
    rw [derivWeierstrassPWeierstrassP, hnx, L.derivWeierstrassP_neg, hz']
    ring

end Corollaries
