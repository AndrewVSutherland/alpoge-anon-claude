module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition3

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3

open WeierstrassCurve

private lemma powIdentity_203 (g₂ g₃ : ℂ) :
    (weierstrassCurve (g₂ / 108) (g₃ / 216)).Δ = g₂ ^ 3 - 27 * g₃ ^ 2 := by
  simp only [weierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma valueEqZero_1472 (g₂ g₃ : ℂ) : (weierstrassCurve (g₂ / 108) (g₃ / 216)).b₂ = 0 := by
  simp [weierstrassCurve, WeierstrassCurve.b₂]

private lemma weierstrassCurve_11 (Λ : PeriodPair) :
    CorollariesCondition_2 (weierstrassCurve (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
  · simp only [weierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring

private lemma toAffineEquation_3 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    (weierstrassCurve (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Equation (Λ.weierstrassP z)
      (Λ.derivWeierstrassP z / 2) := by
  rw [Affine.equation_iff]
  have h := Λ.derivWeierstrassP_sq z hz
  simp only [weierstrassCurve]
  linear_combination h / 4

theorem powIdentityAffine : CorollariesCondition_143 := by
  intro pointInProof_17 Λ z n hΔ hz hnz
  have hModularFormIdentity_2 : (weierstrassCurve (Λ.g₂ / 108) (Λ.g₃ / 216)).Δ ≠ 0 := by rw [powIdentity_203]; exact hΔ
  have heq := toAffineEquation_3 Λ hz
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero hModularFormIdentity_2).mp heq
  refine ⟨hns, ?_⟩
  obtain ⟨φ, -, hkerImpl, hx⟩ := pointInProof_17 _ Λ (weierstrassCurve_11 Λ)
  have hnφ : n • φ z = 0 := by
    rw [← map_nsmul, hkerImpl, nsmul_eq_mul]
    exact hnz
  have hxz := hx z hz
  rw [valueEqZero_1472, zero_div, sub_zero] at hxz
  cases hφ : φ z with
  | zero => exact absurd ((hkerImpl z).1 hφ) hz
  | some x' y' h' =>
    rw [hφ] at hxz hnφ
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hxz
    subst hxz
    rcases Affine.Y_eq_of_X_eq heq h'.1 rfl with hy | hy
    · subst hy
      exact hnφ
    · have hP : (Affine.Point.some _ _ hns) = -Affine.Point.some _ _ h' := by
        simp only [Affine.Point.neg_some, hy]
      rw [hP, smul_neg, hnφ, neg_zero]

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3
