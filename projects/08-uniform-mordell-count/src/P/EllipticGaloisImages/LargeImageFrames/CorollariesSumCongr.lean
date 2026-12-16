module

public import P.EllipticGaloisImages.AuxiliaryFunctions.ModularGroupRangeFilterCondition
public import P.EllipticGaloisImages.ModularPolynomials.CastRingHomEqPow
public import P.EllipticGaloisImages.ModularPolynomials.SumLeArithmeticFunction

@[expose] public section

namespace Corollaries

open UpperHalfPlane ModularForm

theorem discriminantIdentity_5 : modularFormDiscriminant = discriminantInProof_2 := rfl

theorem rangeFilterIdentity_11 {m : ℕ} (hm : 0 < m) :
    rangeFilter_3 m = UpperHalfPlaneMatrixGroupsTheory_2.divisorsAntidiagonalBiUnion m := by
  ext x
  rw [UpperHalfPlaneMatrixGroupsTheory_2.mulIff_5]
  simp only [rangeFilter_3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, hm.ne', h2⟩
  · rintro ⟨h1, -, h2⟩
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at h1; omega
    have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at h1; omega
    have h3 : x.1 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_right x.1 hd
    have h4 : x.2.2 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_left x.2.2 ha
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩

theorem upperHalfPlaneMem {m : ℕ} (hm : 0 < m) {τ : ℍ} {pt : ℕ × ℕ × ℕ → ℍ}
    (hptImpl : ∀ x ∈ rangeFilter_3 m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) :
    ∀ x ∈ UpperHalfPlaneMatrixGroupsTheory_2.divisorsAntidiagonalBiUnion m, pt x = UpperHalfPlaneMatrixGroupsTheory_2.ofComplexInProof_2 x τ := by
  intro x hx
  apply UpperHalfPlane.ext
  rw [UpperHalfPlaneMatrixGroupsTheory_2.ofComplexEqAdd hx, hptImpl x (by rwa [rangeFilterIdentity_11 hm])]

theorem rangeCardPos : PrimePolynomialCondition := by
  intro l hl
  refine ⟨UpperHalfPlaneMatrixGroupsTheory_2.rangeCard_3 l,
    UpperHalfPlaneMatrixGroupsTheory_2.natDegreeEqMul hl,
    UpperHalfPlaneMatrixGroupsTheory_2.leadingCoeffIdentity hl,
    UpperHalfPlaneMatrixGroupsTheory_2.castRingHomEqPow_2 hl, ?_⟩
  intro τ pt hptImpl
  rw [rangeFilterIdentity_11 hl.pos, discriminantIdentity_5, UpperHalfPlaneMatrixGroupsTheory_2.rangeCardEqDiscriminant]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [upperHalfPlaneMem hl.pos hptImpl x hx]

theorem rangeCardProdCongr : IsSquarePolynomialCondition := by
  intro m hm hsq
  refine ⟨UpperHalfPlaneMatrixGroupsTheory_2.rangeCard_3 m,
    UpperHalfPlaneMatrixGroupsTheory_2.isUnitRangeCard hm hsq, ?_⟩
  intro τ pt hptImpl
  rw [rangeFilterIdentity_11 hm, discriminantIdentity_5, UpperHalfPlaneMatrixGroupsTheory_2.rangeCardEqDiscriminant]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [upperHalfPlaneMem hm hptImpl x hx]

theorem corollariesInProof_147 : MatrixIsSquareCondition :=
  fun A hA τ hτ ↦ UpperHalfPlaneMatrixGroupsTheory_2.isIntegralDiscriminant A hA τ hτ

theorem corollariesSumCongr : ModularGroupRangeFilterCondition := by
  intro m hm τ hτ hτ2 pt hptImpl
  rw [rangeFilterIdentity_11 hm]
  calc ∑ x ∈ UpperHalfPlaneMatrixGroupsTheory_2.divisorsAntidiagonalBiUnion m, Corollaries.corollariesInProof_29 (pt x)
      = ∑ x ∈ UpperHalfPlaneMatrixGroupsTheory_2.divisorsAntidiagonalBiUnion m,
          UpperHalfPlaneMatrixGroupsTheory_2.corollariesInProof_29 (UpperHalfPlaneMatrixGroupsTheory_2.ofComplexInProof_2 x τ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [upperHalfPlaneMem hm hptImpl x hx]; rfl
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        UpperHalfPlaneMatrixGroupsTheory_2.sumLeArithmeticFunction_2 hm hτ hτ2

end Corollaries
