module
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field

theorem ModelCondition.algebraMapInProof_12 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {algebraMapInProof : ℝ} {m0 : ℕ}
    (hL : ModelCondition h algebraMapInProof m0) (τ : L ≃ₐ[ℚ] L) : BasisOneLeCardLeHouseData (h.linearIndependentMemSubmodule τ) algebraMapInProof := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.finrankPos
      cover := hL.cover τ
      sumBound_7 := fun a j => (hL.house τ a).1 j
      normLeHeight := fun a => (hL.house τ a).2 }

end ZeroFreeHalfPlane.Field
