module
public import P.SmallPlaneModels.DifferentialsAndResidues.SubalgebraRedCondition
public import P.SmallPlaneModels.DifferentialsAndResidues.RedIdentity2
public import P.SmallPlaneModels.DifferentialsAndResidues.WithZeroBound

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K]

private theorem aLeB_39 {a b c : ℤᵐ⁰} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  simpa [inv_mul_cancel_left₀ hc] using mul_le_mul_right h c⁻¹

private theorem aLeWithZero_2 {a b : ℤᵐ⁰} {n : ℤ} (h : WithZero.exp n * a ≤ b) :
    a ≤ WithZero.exp (-n) * b := by
  calc a = (WithZero.exp n)⁻¹ * (WithZero.exp n * a) :=
        (inv_mul_cancel_left₀ WithZero.exp_ne_zero a).symm
    _ ≤ (WithZero.exp n)⁻¹ * b := mul_le_mul_right h _
    _ = WithZero.exp (-n) * b := by rw [WithZero.exp_neg]

namespace RedCoordAlgebraMapRedData
variable {M : RedCoordAlgebraMapRedData p k K A} {E : α → A} {P : valuationSubringInProof k K} (hx : CoeffSubfieldCondition k M.algebraMapIdentity) {φ ψ : M.Lift}
include hx

theorem RelIndexCondition.redInverse (hφ : M.RelIndexCondition E P φ)
    (h : P.1 (ψ.logHeightLeFinrank_3 M.coord - φ.logHeightLeFinrank_3 M.coord) ≤ WithZero.exp (-(p * supportValuationSubring k M.algebraMapIdentity P))) :
    M.RelIndexCondition E P ψ := by
  intro b hb a
  have hd := oneIdentity_3 hx
  have h1 := hφ b hb a
  have hr : P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
    rw [map_mul, M.redIdentity_8, map_mul, map_inv₀]
    have hb0Impl : P.1 (M.red (E b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hb.1
    calc P.1 (M.red (E a)) * (P.1 (M.red (E b)))⁻¹ ≤ P.1 (M.red (E b)) * (P.1 (M.red (E b)))⁻¹ :=
          mul_le_mul_left (hb.2 a) _
      _ = 1 := mul_inv_cancel₀ hb0Impl
  have hD := withZeroBound_4 hx P hr
  have hsub := M.subEqRed hd φ ψ (E a * Ring.inverse (E b))
  rw [sub_eq_iff_eq_add'] at hsub
  rw [hsub]
  refine Valuation.map_add_le _ h1 ?_
  rw [map_mul, map_pow]
  calc _ ≤ WithZero.exp (supportValuationSubring k M.algebraMapIdentity P) ^ p * WithZero.exp (-(p * supportValuationSubring k M.algebraMapIdentity P)) :=
        mul_le_mul' (pow_le_pow_left' hD p) h
    _ = 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]

theorem RelIndexCondition.coordLeWithZero (hc : M.SubalgebraRedCondition E P) (hφ : M.RelIndexCondition E P φ) (hψ : M.RelIndexCondition E P ψ) :
    P.1 (ψ.logHeightLeFinrank_3 M.coord - φ.logHeightLeFinrank_3 M.coord) ≤ WithZero.exp (-(p * supportValuationSubring k M.algebraMapIdentity P)) := by
  obtain ⟨z, hz, hDistStrictBound⟩ := hc
  have hd := oneIdentity_3 hx
  have h1 := ((redBound_3.1 hz) φ hφ).2
  have h2 := ((redBound_3.1 hz) ψ hψ).2
  have hle : P.1 (ψ.logHeightLeFinrank_3 z - φ.logHeightLeFinrank_3 z) ≤ 1 := Valuation.map_sub_le _ h2 h1
  rw [M.subEqRed hd φ ψ z, map_mul, map_pow, hDistStrictBound, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  exact (aLeWithZero_2 hle).trans_eq (mul_one _)

theorem RelIndexCondition.redInverseSubZero (hφ : M.RelIndexCondition E P φ) {u : A} (hu : derivationRatFunc k M.algebraMapIdentity (M.red u) ≠ 0)
    (h : P.1 (φ.logHeightLeFinrank_3 u) ≤ P.1 (derivationRatFunc k M.algebraMapIdentity (M.red u)) ^ p * WithZero.exp (-(p * supportValuationSubring k M.algebraMapIdentity P)))
    (hψ : ψ.logHeightLeFinrank_3 u = 0) : M.RelIndexCondition E P ψ := by
  refine RelIndexCondition.redInverse hx hφ ?_
  have hd := oneIdentity_3 hx
  have hsub := M.subEqRed hd ψ φ u
  rw [hψ, sub_zero] at hsub
  rw [hsub, map_mul, map_pow] at h
  have hD : P.1 (derivationRatFunc k M.algebraMapIdentity (M.red u)) ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu)
  rw [Valuation.map_sub_swap]
  exact aLeB_39 hD h

theorem RelIndexCondition.mapZeroWithZero (hφ : M.RelIndexCondition E P φ) {u : A} (hu : u ∈ M.subalgebraInProof_27 E P)
    (h : P.1 (derivationRatFunc k M.algebraMapIdentity (M.red u)) = WithZero.exp (supportValuationSubring k M.algebraMapIdentity P)) (hψ : ψ.logHeightLeFinrank_3 u = 0) :
    M.RelIndexCondition E P ψ := by
  refine RelIndexCondition.redInverseSubZero hx hφ ?_ ?_ hψ
  · intro h0
    rw [h0, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  · rw [h, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]
    exact ((redBound_3.1 hu) φ hφ).2

theorem RelIndexCondition.logHeightLeBound (hc : M.SubalgebraRedCondition E P) (hφ : M.RelIndexCondition E P φ) :
    P.1 (M.algebraMapIdentity ^ (p - 1) + derivationRatFunc k M.algebraMapIdentity (φ.logHeightLeFinrank_3 M.coord)) ≤
      WithZero.exp ((1 - (p : ℤ)) * supportValuationSubring k M.algebraMapIdentity P) := by
  obtain ⟨z, hz, hDistStrictBound⟩ := hc
  have hd := oneIdentity_3 hx
  obtain ⟨hz0Impl, hz1Impl⟩ := (redBound_3.1 hz) φ hφ
  have hle : P.1 (M.red z ^ (p - 1) * derivationRatFunc k M.algebraMapIdentity (M.red z) + derivationRatFunc k M.algebraMapIdentity (φ.logHeightLeFinrank_3 z)) ≤
      WithZero.exp (supportValuationSubring k M.algebraMapIdentity P) := by
    refine Valuation.map_add_le _ ?_ (withZeroBound_4 hx P hz1Impl)
    rw [map_mul, map_pow, hDistStrictBound]
    exact mul_le_of_le_one_left' (pow_le_one' hz0Impl _)
  rw [M.redIdentity_5 _ hd φ z, map_mul, map_pow, hDistStrictBound, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  refine (aLeWithZero_2 hle).trans_eq ?_
  rw [← WithZero.exp_add]
  congr 1
  ring

end RedCoordAlgebraMapRedData
end Arithmetic.CurveReduction
