module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MeasureTheory

theorem algebraMapCoord : TopFormModelSmulCondition := by
  intro g L K _ _ _ m c hc s
  change ∫⁻ z : Fin g → ℂ, ∑' φ : {φ : m.ring →+* ℂ //
      φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
      (‖φ.1 (algebraMap L m.ring c * m.coeff)‖₊ : ENNReal) ^ 2 = _
  rw [TopFormModel.eNNReal,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun φ => ?_
  have hc' : φ.1 (algebraMap L m.ring c) = s c := by
    exact RingHom.congr_fun φ.2.1 c
  rw [map_mul, hc', nnnorm_mul, ENNReal.coe_mul, mul_pow]

end Arithmetic.AbelianHeights
