module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

open PeriodPair

private theorem valueEqZero_1464 (L : PeriodPair) {e : ℂ}
    (h₁ : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0) (h₂ : 6 * e ^ 2 - L.g₂ / 2 = 0) :
    corollariesInProof_11 L = 0 := by
  have hg₂ : L.g₂ = 12 * e ^ 2 := by linear_combination -2 * h₂
  have hg₃ : L.g₃ = -8 * e ^ 3 := by linear_combination -h₁ - e * hg₂
  rw [corollariesInProof_11, hg₂, hg₃]
  ring

theorem meromorphicOrderAtWeierstrassP : CorollariesCondition_322 := by
  intro argumentInProof_16 wittVector_118 L z
  refine ⟨fun hz => ?_, fun hz hMulMemLattice_2 => ?_, fun hMulMemLattice_2 => ?_⟩
  · have hP : meromorphicOrderAt L.weierstrassP z = ((-2 : ℤ) : WithTop ℤ) := by
      rw [L.order_weierstrassP z hz]
      rfl
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hP
  · have han := L.analyticOnNhd_derivWeierstrassP z hz
    have h0 : L.derivWeierstrassP z = 0 := ((argumentInProof_16 L).2 z hz).2 hMulMemLattice_2
    have hNeInProof : 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 ≠ 0 := fun h =>
      (argumentInProof_16 L).1 <| valueEqZero_1464 L
        (by rw [← L.derivWeierstrassP_sq z hz, h0, zero_pow two_ne_zero]) h
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0
      ((wittVector_118 L z hz).2.deriv ▸ hNeInProof)]
    rfl
  · have hz : z ∉ L.lattice := fun hz => hMulMemLattice_2 (by rw [two_mul]; exact add_mem hz hz)
    have han := L.analyticOnNhd_derivWeierstrassP z hz
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.mpr (mt ((argumentInProof_16 L).2 z hz).1 hMulMemLattice_2)]
    rfl

end Corollaries
