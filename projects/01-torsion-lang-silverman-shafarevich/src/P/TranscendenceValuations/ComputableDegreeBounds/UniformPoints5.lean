import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.SurjectiveIffValuation

set_option autoImplicit false
noncomputable section
namespace UniformPoints.IsTranscendenceBasisTopTheory
open MvPolynomial IntermediateField Set
open UniformBoundedness.ReductionModP.J (evalInProof evalBoundInProof_6)

theorem uniformPoints_33 (uniformPoints_13 : UniformPoints.IsAlgClosedMvPolynomialCondition_3) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.IsAlgClosedUniformBoundsCondition := by
  intro k K _ _ _ _ fg σ _ _ u D isHomogeneousIdentity m f pole valuationLtOne
  obtain ⟨η, q, χ, A, B, i, D', top, hUniformBoundsEqBy, vanishingIdealEqIdeal, z, q0, q1Impl, powIdentityMembership, submoduleMatrix_20, e⟩ := pole
  have id := ((uniformPoints_13 k K σ).2 η hUniformBoundsEqBy.tb.1).1 χ z vanishingIdealEqIdeal
  obtain ⟨O, natDegreeBound, m1, subringInProof_24, prodEqMul, st⟩ := surjectiveIffValuation top (o := none) (i := some i) (Option.some_ne_none i).symm (hUniformBoundsEqBy.tb.1.ne_zero i) z
    (fun a p => Ideal.mem_span_singleton.1 (id.le p)) q0 q1Impl submoduleMatrix_20
  obtain ⟨w, hw, l⟩ := valuationLtOne O ⟨natDegreeBound, fun c => by simpa using m1 (C c)⟩
  have ch := ((vEqZero k K fg σ u isHomogeneousIdentity.tb).2 _ D' hUniformBoundsEqBy).2 D isHomogeneousIdentity w
  have j1Impl : O.valuation (evalInProof D' w) ≤ 1 := evalBoundInProof_6 w fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (st _ (fun j p => by
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 p
    rw [show D' (τ b) (η (some j)) = _ from hUniformBoundsEqBy.dual (τ b) j]
    split_ifs
    · exact one_mem _
    · exact zero_mem _) _ (hw b))
  have maxLeMaxRightMap : f * evalInProof D' u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    rw [one_mul] at l
    refine (mul_le_mul' l le_rfl).trans ?_
    rw [← mul_pow, ← map_mul, mul_comm, ← ch]
    exact pow_le_one' j1Impl m
  obtain ⟨b0Impl, mBImpl⟩ := prodEqMul B powIdentityMembership
  refine subringInProof_24 ?_
  rw [show (η (some i))⁻¹ = aeval η A * (f * evalInProof D' u ^ m) * (aeval η B)⁻¹ from inv_eq_of_mul_eq_one_right (by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, mul_inv_cancel₀ b0Impl])]
  exact mul_mem (mul_mem (m1 A) maxLeMaxRightMap) mBImpl
end UniformPoints.IsTranscendenceBasisTopTheory
