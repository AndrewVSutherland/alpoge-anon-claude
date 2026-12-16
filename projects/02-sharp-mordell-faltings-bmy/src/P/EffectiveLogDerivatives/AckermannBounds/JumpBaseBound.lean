import P.EffectiveFunctionFields.BirationalPresentations.Arithmetic
import P.SmallPlaneModels.WittVectorCoeffs.ExistsComputableArithmetic
import P.EffectiveVojtaInequality.RestrictionOfScalars.ComputableBaseBound
import P.SmallPlaneModels.WittVectorCoeffs.NumberFieldHeightOneSpectrum
import P.EffectiveLogDerivatives.AckermannBounds.JumpLeAck

namespace Arithmetic.AckermannBounds.NatAddToCompTheory_2

open Arithmetic.V.EffectiveForm

def jumpBaseBound_3 (g d : ℕ) : ℕ := jump^[15] (jump^[8] (baseBound E.constantZero blockSize)) (g + d)

theorem arithmeticInProof_300 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    Arithmetic.CurveReduction.NumberFieldFinrankCondition_104 g d (jumpBaseBound_3 g d : ℕ) :=
  Arithmetic.CurveReduction.jumpInProof_21 Arithmetic.CurveReduction.EffectiveFormImpl.jumpBaseBound_2.arithmeticInProof_209 hg d

theorem computableInProof_134 : Computable₂ jumpBaseBound_3 :=
  (Arithmetic.CurveReduction.computableArithmetic (Arithmetic.CurveReduction.computableArithmetic Arithmetic.CurveReduction.EffectiveFormImpl.computableBaseBound 8) 15).comp
    Primrec.nat_add.to_comp

theorem existsComputableArithmetic :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → Arithmetic.CurveReduction.NumberFieldFinrankCondition_104 g d (A g d) :=
  ⟨jumpBaseBound_3, computableInProof_134, fun _ d hg => arithmeticInProof_300 hg d⟩

theorem arithmeticInProof_234 : Arithmetic.CurveReduction.NumberFieldHeightOneSpectrum_70 :=
  Arithmetic.CurveReduction.sizeCondition Arithmetic.CurveReduction.EffectiveFormImpl.arithmeticInProof_212

theorem arithmeticAck {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : Arithmetic.CurveReduction.NumberFieldFinrankCondition_104 g d (ack 28 (g + d + 5) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ hp hf hgen S hS
  obtain ⟨z, G, h₁, h₂, h₃, h₄, h₅⟩ := arithmeticInProof_300 hg d F hd K L hp hf hgen S hS
  refine ⟨z, G, h₁, h₂, h₃, h₄, h₅.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (Arithmetic.CurveReduction.EffectiveFormImpl.jumpLeAck_9 (g + d))) ?_)⟩
  have h₆ : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  exact add_nonneg (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _))) (Real.log_nonneg h₆)

end Arithmetic.AckermannBounds.NatAddToCompTheory_2
