import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.TranscendenceBasisExistence.IsDiscreteValuationRingTrdeg
import P.TranscendenceValuations.ComputableDegreeBounds.IntermediateFieldRangeSubsetIff
set_option autoImplicit false

open MvPolynomial UniformBoundedness.ReductionModP.J

namespace UniformPoints.FiniteRangeIntermediateFieldTheory

theorem up (uniformPoints_13 : UniformPoints.IsAlgClosedMvPolynomialCondition_3) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.LieFinrankCondition := by
  rintro k F L _ _ _ _ _ _ _ _ K _ _ j cl ⟨hj, aevalLeMul⟩ σ _ _ u m f ⟨η, q, χ, A, B, i, D, top, isHomogeneousIdentity, ir, e1, e2, e3Impl, e4, e5, e6⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have top' := ProdInvDistribInvLeOneTheory.top (F := F) j η top hj
  obtain ⟨D', hUniformBoundsEqBy, -⟩ := (vEqZero F L (IntermediateField.fg_def.2 ⟨_, Set.finite_range (j ∘ η), top'⟩) σ (j ∘ η ∘ some)
    (UniformBounds.ValuationSurjectivePosIffTheory.trdegEqCardinal hj aevalLeMul isHomogeneousIdentity.tb)).1
  have J : evalInProof D' (j ∘ u) = j (evalInProof D u) := by
    rw [evalInProof, evalInProof, AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun a b => UniformBounds.ValuationSurjectivePosIffTheory.aevalIdentity_5 j isHomogeneousIdentity.tb isHomogeneousIdentity.dual hUniformBoundsEqBy.dual a (u b))
  have ev := ProdInvDistribInvLeOneTheory.ev (F := F) j η q
  refine ⟨j ∘ η, algebraMap k F ∘ q, map (algebraMap k F) χ, map (algebraMap k F) A, map (algebraMap k F) B, i, D', top', hUniformBoundsEqBy,
    ((uniformPoints_13 k F (Option σ)).1 cl χ).2 ir, by rw [(ev χ).1, e1, map_zero], by rw [(ev χ).2, e2, map_zero], ?_, ?_, ?_, ?_⟩
  · rw [pderiv_map, (ev _).2]
    exact (_root_.map_ne_zero _).2 e3Impl
  · rw [(ev _).2]
    exact (_root_.map_ne_zero _).2 e4
  · rw [Function.comp_apply, e5, map_zero]
  · rw [(ev _).1, (ev _).1, e6, J, map_mul, map_mul, map_mul, map_pow, Function.comp_apply]

end UniformPoints.FiniteRangeIntermediateFieldTheory
