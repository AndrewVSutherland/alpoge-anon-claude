import P.ArithmeticVariants.GrowthSteps.ClsPrimesCondition
import P.ArithmeticVariants.GrowthSteps.QuotOfSizeCard

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.UniformlyEncardCondition_2
open Fintype (card)

theorem quotOfSizeElim_2 : CharZeroElimCondition := by
  intro K γ σ τ _ _ _ _ _ s r 𝒮 c t ϑ z l w g₀ φ hφ ζ hζ i hW hB hA hValuePos_4 hreg
  have hz : ∀ k, QuotOfSize 1 w (Sum.elim z (0 : Fin s → K) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using quotOfSize_14 (w := w) (ζ k)
    · exact quotOfSize_5 1
  have hcoord := hreg.2.2 l
  unfold FieldCharZeroCharZeroData.coordImpl at hcoord
  have hA0Impl : Arithmetic.V.evalDerivation c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hcoord; exact hcoord rfl
  have hB0 : Arithmetic.V.evalDerivation c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hcoord; exact hcoord rfl
  have hEAImpl := quotOfSize (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSizeArithmetic c t φ hφ hValuePos_4 hA)
  have algebraMapInProof_155 := quotOfSize (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSizeArithmetic c t φ hφ hValuePos_4 hB)
  have hsA := quotOfSizeCard_11 𝒮 c t ϑ _ φ hφ hz hValuePos_4 hA hW hreg.2.1
  have hsB := quotOfSizeCard_11 𝒮 c t ϑ _ φ hφ hz hValuePos_4 hB hW hreg.2.1
  have key := quotOfSize_4 (quotOfSize_14 (w := w) i)
    (quotOfSize_3 (quotOfSize_2 hsA hEAImpl hA0Impl) (quotOfSize_2 hsB algebraMapInProof_155 hB0))
  refine quotOfSize ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
