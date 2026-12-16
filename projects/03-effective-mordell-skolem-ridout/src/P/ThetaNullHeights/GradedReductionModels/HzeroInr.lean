module
public import P.ThetaNullHeights.GradedReductionModels.ConePrimeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem hzeroInr_2 : ArithmeticAbelianHeightsCondition_311 := by
  intro hwInProof 𝒞 p _ k _ x g w P hI hP hg hNeInProof hw
  by_contra! hzeroImpl
  have hpos : ∀ y, 0 < 𝒞.wt y → (x (.inr y)).coeff 0 = 0 :=
    hwInProof 𝒞 k (fun l => (x l).coeff 0) (fun G hG => aevalEqZero_32 (hI G hG)) hzeroImpl
  rw [P.as_sum, map_sum] at hNeInProof
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  rw [ev, aeval_monomial] at hsne
  have hvalImpl : ∀ v ∈ s.support, (x v.1.1).coeff v.1.2 ≠ 0 := fun v hvImpl h0 => hsne <| by
    rw [Finsupp.prod, Finset.prod_eq_zero hvImpl (by rw [h0, zero_pow (Finsupp.mem_support_iff.mp hvImpl)]),
      mul_zero]
  have finrankInProof_23 : ∀ v ∈ s.support, 𝒞.expBound v.1.1 * p ^ v.1.2 = p * v.1.2 := by
    intro v hvImpl
    rcases depthIdentity v with ⟨m | y, rfl⟩ | ⟨m, rfl⟩
    · exact absurd (hzeroImpl m) (hvalImpl _ hvImpl)
    · have hy : 𝒞.wt y = 0 := by
        by_contra h
        exact hvalImpl _ hvImpl (hpos y (Nat.pos_of_ne_zero h))
      simp [depthInProof_2, Cone.expBound, hy]
    · simp [depthInProof_5, Cone.expBound]
  have hw' : w = p * Finsupp.weight (fun v : elimInr 𝒞.depth => v.1.2) s := by
    rw [← hP (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvImpl => ?_
    rw [smul_eq_mul, smul_eq_mul, finrankInProof_23 v hvImpl, mul_left_comm]
  have hle := (le_weightedTotalDegree _ hs).trans hg
  rcases hw with hdvd | hlt
  · exact hdvd ⟨_, hw'⟩
  · rw [hw'] at hlt
    exact absurd hlt (not_lt.mpr (Nat.mul_le_mul_left p hle))

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
