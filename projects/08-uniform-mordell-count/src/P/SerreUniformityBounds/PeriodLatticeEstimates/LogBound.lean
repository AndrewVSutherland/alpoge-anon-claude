import P.SerreUniformityBounds.PeriodLatticeEstimates.EvenZModArithmeticVariants
import P.SerreUniformityBounds.PeriodLatticeEstimates.NormBound
import P.EllipticGaloisImages.AuxiliaryFunctionBounds.PrimeIsAlgebraic
import P.SerreUniformityBounds.PeriodLatticeEstimates.SubgroupCenter

namespace Arithmetic.SubTranscendentalCondition.GroundNumberFieldCondition_7

open AbcStatement Corollaries Corollaries.WeierstrassCurveBaseChangeTheory Corollaries.EllipticTranscendence Arithmetic.Variants.ModularFormHeights NumberField Module Real

theorem subgroupCenter_2 : CorollariesCondition_34 :=
  normBoundInProof_46 cRelationLinearCombination hderivHP_3 hevenLatticeHdescHbasis corollariesInProof_34
    existsPrimeOrderOfDvdCardOut subgroupCenter

theorem evenZModArithmeticVariants : NumberFieldWeierstrassCurveCondition_13 :=
  primeIsAlgebraic evenZModArithmeticVariants_2 zMod_82 mapOne modularGroupExistsSmulMemFd

theorem relativeInequalityAt_29 (d : ℕ) : RelativeInequalityAt d (1 / 50) (arithmeticInProof_156 d 49) := by
  have h := relativeInequalityAt_8 d 49
  norm_num at h ⊢
  exact h

theorem logBound_624 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (hΔ : W.Δ ≠ 0) (hValueNonneg_31 : PeriodPairLatticeCondition_2 W) (hp : p.Prime) (hN : CorollariesCondition_9 W p) (c γ d : ℕ) (A : ℝ)
    (hγ : γ = 120) (hc : c = 10 ^ 700) (hd : finrank ℚ F = d)
    (hA : A = arithmeticInProof_156 d 49) :
    (p : ℝ) ≤ corollariesInProof_4 + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ :=
  arithmeticInProof_76.2.2 c γ d A (hc ▸ hγ ▸ subgroupCenter_2.2) (hA ▸ relativeInequalityAt_29 d) F hd W p hΔ hValueNonneg_31 hp hN

end Arithmetic.SubTranscendentalCondition.GroundNumberFieldCondition_7
