module
public import P.DiophantineApplications.SectorPacking.SectorPacking2

@[expose] public section

namespace Arithmetic.Deduction.SectorPacking
open Arithmetic.Deduction.BinaryValues

private theorem addMembership_27 {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ arithmeticDeduction α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

theorem totalDegreeInjOn : EvalConditionCondition_3 := by
  intro mapsToInProof mapsToInProof_3 evenIffTwoDvd f α hP
  by_contra hdegImpl
  have h3 : 3 ≤ f.totalDegree := by omega
  have hα : 0 < α := hP.1
  have hinj := hP.2.injOn
  obtain ⟨L, n₀, hL⟩ := evenIffTwoDvd f α hP (mapsToInProof_3 f α hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / α)
  have hSubmoduleIdentity_18 : 1 ≤ (k : ℝ) * α := (div_le_iff₀ hα).1 hk
  choose g hDiscrEqOne hgvImpl using fun m : ℕ => hP.2.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := mapsToInProof
    (L.image (fun l => (l.1 - Polynomial.C (k : ℚ) * l.2, l.2)) ∪
      (Finset.range n₀).image fun m =>
        (Polynomial.C (((g m).1 : ℚ) - k * (g m).2), Polynomial.C ((g m).2 : ℚ)))
  have hpD : ((x : ℤ) + k * y, (y : ℤ)) ∈ {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ arithmeticDeduction α} :=
    addMembership_27 hα hSubmoduleIdentity_18 x y
  obtain ⟨n, hn⟩ := hP.2.mapsTo hpD
  by_cases hlt : n < n₀
  · have hg : g n = ((x : ℤ) + k * y, (y : ℤ)) :=
      hinj (hDiscrEqOne n) hpD (by rw [hgvImpl n, hn])
    refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0 ?_
    simp only [Polynomial.eval_C, hg]
    push_cast
    ring_nf
  · obtain ⟨l, hl, z, hz, hvalImpl, hNormStrictBound⟩ := hL n (not_lt.1 hlt)
    have hPowEqPolynomial_2 : z = ((x : ℤ) + k * y, (y : ℤ)) := hinj hz hpD (by rw [hvalImpl, hn])
    subst hPowEqPolynomial_2
    simp only [Prod.mk.injEq] at hNormStrictBound
    refine hxy _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)) n ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hNormStrictBound.1, hNormStrictBound.2]
    push_cast
    ring_nf

end Arithmetic.Deduction.SectorPacking
