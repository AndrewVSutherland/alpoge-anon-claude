import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition
import P.TranscendenceValuations.TranscendenceBasisExistence.IsDiscreteValuationRingTrdeg
import P.TranscendenceValuations.TranscendenceBasisExistence.ZilberPinkConjectureEqToL
set_option autoImplicit false
namespace UniformBounds.FgExistsEqAevalTheory
theorem den (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformBounds.IsAlgClosedMvPolynomialCondition_2 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fr σ ι _ _ _ z D x m c g fg isHomogeneousIdentity valuationLtOne
  have t := isTranscendenceBasisInProof_19 j isHomogeneousIdentity.tb fr.2
  obtain ⟨D₀, d0, -⟩ := (vEqZero k K fg σ z t).1
  refine sMemEval j t fg isHomogeneousIdentity.tb isHomogeneousIdentity.fg fr.1 g fun O o a b mvPolynomialIff => ?_
  obtain ⟨u, hu, e⟩ := valuationLtOne O ⟨o, a⟩
  have h1 : ht (j ∘ x) O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b (x i)))
  have h2 : O.valuation (UniformBoundedness.ReductionModP.J.evalInProof D u) ≤ 1 := zilberPinkConjectureEqToL O _ fun p q => mvPolynomialIff (D p) (fun y => ⟨_, (UniformBounds.ValuationSurjectivePosIffTheory.aevalIdentity_5 j t d0.dual isHomogeneousIdentity.dual p y).symm⟩) _ (hu q)
  exact (O.valuation_le_one_iff _).1 (e.trans (mul_le_one' (pow_le_one' h1 c) (pow_le_one' h2 m)))
end UniformBounds.FgExistsEqAevalTheory
