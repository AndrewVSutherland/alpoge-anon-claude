import P.SiegelModularVarieties.AnalyticDiscs.IsSaturated

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MeasureSubgroupEquivCondition
open TorsionPoints Polynomial
open SiegelModularVarieties.MumfordTateBounds (snocLast)

variable (e : AlgebraicClosure ℚ →+* ℂ)

theorem ex (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : ∃ z, e z = σ (e x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx
  have hs : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  let g : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := (σ : ℂ →+* ℂ).toRatAlgHom.comp e.toRatAlgHom
  have hy : g x ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hp, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  rw [← hs.image_rootSet e.toRatAlgHom] at hy
  obtain ⟨z, -, hz⟩ := hy
  exact ⟨z, hz⟩

def f (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : AlgebraicClosure ℚ := (ex e σ x).choose

theorem torsionPointsEq_2 (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : e (f e σ x) = σ (e x) := (ex e σ x).choose_spec

theorem eventuallyAllEventuallyAllFiniteGt {σ : ℂ ≃+* ℂ} {x y : AlgebraicClosure ℚ} (h : e y = σ (e x)) : f e σ x = y :=
  e.injective (by rw [torsionPointsEq_2, h])

def g {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : snocLast} (hK : ∀ x : K, e x ∈ k) (σ : subgroupRingAut k) :
    AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ where
  toFun := f e σ.1
  invFun := f e σ.1⁻¹
  left_inv x := eventuallyAllEventuallyAllFiniteGt e (by rw [torsionPointsEq_2]; exact (σ.1.symm_apply_apply _).symm)
  right_inv x := eventuallyAllEventuallyAllFiniteGt e (by rw [torsionPointsEq_2]; exact (σ.1.apply_symm_apply _).symm)
  map_mul' x y := eventuallyAllEventuallyAllFiniteGt e (by simp [torsionPointsEq_2])
  map_add' x y := eventuallyAllEventuallyAllFiniteGt e (by simp [torsionPointsEq_2])
  commutes' c := eventuallyAllEventuallyAllFiniteGt e ((mem_fixingSubgroup_iff (RingAut ℂ)).1 σ.2 _ (hK c)).symm

theorem torsionPointsEq_5 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : snocLast} (hK : ∀ x : K, e x ∈ k) (σ : subgroupRingAut k)
    (x : AlgebraicClosure ℚ) : g e hK σ x = f e σ.1 x := rfl

def r {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : snocLast} (hK : ∀ x : K, e x ∈ k) :
    subgroupRingAut k →* (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) where
  toFun := g e hK
  map_one' := AlgEquiv.ext fun x => eventuallyAllEventuallyAllFiniteGt e (y := x) rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, torsionPointsEq_5, torsionPointsEq_5, torsionPointsEq_5]
    exact eventuallyAllEventuallyAllFiniteGt e (by rw [torsionPointsEq_2, torsionPointsEq_2]; rfl)

theorem torsionPointsEq_3 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : snocLast} (hK : ∀ x : K, e x ∈ k) (σ : subgroupRingAut k)
    (x : AlgebraicClosure ℚ) : e (r e hK σ x) = σ.1 (e x) := torsionPointsEq_2 e _ _

end TorsionPoints.P.MeasureSubgroupEquivCondition
