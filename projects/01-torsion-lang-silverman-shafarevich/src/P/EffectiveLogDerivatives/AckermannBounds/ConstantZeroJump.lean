import P.EffectiveVojtaInequality.SizeCalculusRules.RelationsLemmas
import P.EffectiveLogDerivatives.AckermannBounds.ConstantZero
import P.ThetaNullHeights.SizedThetaPresentations.ENNReal

namespace Arithmetic.AckermannBounds.ComputableConstTheory

open Arithmetic.AbelianHeights Arithmetic.AbelianHeights.SizedThetaPresentations Arithmetic.AbelianHeights.SpecialLinearGroupData Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra

def jumpRangeRangeSlope (t : ℕ) : ℕ := 2 * jumpRange (rangeSlope arithmeticAbelianHeights_13) t

theorem coneCondition_16 : ConeCondition_8 jumpRangeRangeSlope dualInProof_17 := by
  intro g hg
  obtain ⟨h₀, h⟩ := (eNNRealGt relationsInProof_4.hGGIndep SizeCalculus.hspanHsize).1 g hg
  refine ⟨h₀, fun M hM hd => ?_⟩
  obtain ⟨𝒞, hθ, hs, hS⟩ := h M hM hd
  have le : eNNReal_5 g M ≤ jumpRangeRangeSlope (g + M) := Nat.le_mul_of_pos_left _ two_pos
  exact ⟨𝒞, _, le, hθ, hstInProof le hs, hS⟩

def arithmeticDual : ℕ → ℕ → ℕ := arithmeticInProof_12 dualInProof_17

def constantZeroJump : ℕ → ℕ → ℕ → ℕ → ℕ := constantZeroInProof_4 jumpRangeRangeSlope jumpInProof_3 (jump (jump jumpInProof_3))

theorem leRflConstantZero : MatrixSiegelCondition_21 arithmeticDual constantZeroJump :=
  have l := (relationsInProof_4.hGGIndepHspanHsize.2.2.2.2 _ fun _ => le_rfl).2.1
  constantZeroInProof_3 l.2.2.2.2.1 l.2.2.1 (relationsInProof_4.dualInProof_10 relationsInProof_4.hGGIndepHspanHsize.2.1 _ fun _ => le_rfl) coneCondition_16

theorem sizeComputableHGGIndep : ComputableCondition_16 :=
  computableConstantZero_2 (sizeComputable relationsInProof_4.hGGIndep SizeCalculus.hspanHsize)

end Arithmetic.AckermannBounds.ComputableConstTheory
