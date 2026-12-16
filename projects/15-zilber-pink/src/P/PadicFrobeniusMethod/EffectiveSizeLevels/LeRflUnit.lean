import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeRflUnit
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hInlGt
open Matrix
theorem leRflUnit_2 : SubalgebraMvPolynomialCondition := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.matrixSubring_3
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (FrobeniusMatrices.analyticAtGtDet a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((FrobeniusMatrices.isAlgebraicValuation a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _
end PureShimura.PadicFrobenius.hInlGt
