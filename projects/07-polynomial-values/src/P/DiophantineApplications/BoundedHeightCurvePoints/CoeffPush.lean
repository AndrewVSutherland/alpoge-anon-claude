module
public import P.DiophantineApplications.BoundedHeightCurvePoints.BirationalData
public import P.DiophantineApplications.BoundedHeightCurvePoints.RangeNatDegree

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
open Polynomial Corollaries.IntegralPointsOnCurves.CharZeroMonicCondition

theorem coeffPush : CharZeroMonicCondition := by
  intro k _ _ n P H _ hP hSumMemRange hH algebraMapInProof_158 hHn
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := rangeNatDegree_17 φ H with hGdef
  have hG0Impl : G ≠ 0 := fun h => hφ (by rw [← coeffIdentity_121, ← hGdef, h]; simp)
  have hRenameIdentity : G.natDegree ≤ H.natDegree := natDegreeBound_18 φ H
  have hCoeffMemSubring : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (coeffBound_9 φ H i).trans (hHn i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h hG0Impl
    omega
  have key := Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData.natDegreeEqZeroOrPos (2 * n) P G hP hdvd (arithmeticCoeffCondition hSumMemRange.1 hSumMemRange.2)
    (arithmeticCoeffCondition (by have := hSumMemRange.1; omega) hCoeffMemSubring)
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro z ⟨hz1Impl, hz2⟩
    refine ⟨hz1Impl, ?_⟩
    simp only [hGdef, evalEvalIdentity_2 φ H hHn, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
