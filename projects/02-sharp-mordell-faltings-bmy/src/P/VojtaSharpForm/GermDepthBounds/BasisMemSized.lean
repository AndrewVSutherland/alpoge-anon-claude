module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ
import P.VojtaSharpForm.GermDepthBounds.GermCondition
import P.VojtaSharpForm.GermDepthBounds.MemSized
import P.VojtaSharpForm.GermDepthBounds.IsTranscendenceBasisIntermediate
import P.VojtaSharpForm.GermDepthBounds.Basis
import P.VojtaSharpForm.GermDepthBounds.OptionEquivLeftInjective
import P.VojtaSharpForm.GermDepthBounds.GermCondition4
import P.VojtaSharpForm.GermDepthBounds.Polynomial
import P.VojtaSharpForm.GermDepthBounds.ElimMapZero
import P.VojtaSharpForm.GermDepthBounds.MvPolynomial2
import P.VojtaSharpForm.GermDepthBounds.LogNonnegHL
import P.VojtaSharpForm.GermDepthBounds.SizeBoundArithmetic

@[expose] public section

namespace Arithmetic.V.SharpForm

theorem basisMemSized : DualConditionCondition_6 := by
  intro sumElimInProof_5 hSized F _ _ 𝒢 a X L
  have hexpImpl := isTranscendenceBasisIntermediate_5 sumElimInProof_5
  have aevalEqEvalEval := basisInProof_3 hSized
  refine ⟨fun X' L' f h₁ h₂ h₃ hf ↦ germCondition_2 F 𝒢 X L X' L' f h₁ h₂ h₃ hf,
    fun hX ↦ memSized F 𝒢 X L hX, hexpImpl F 𝒢,
    fun ι _ y P h₁ h₂ h₃ h₄ h₅ h₆ ↦ aevalEqEvalEval F 𝒢 a X L ι y P h₁ h₂ h₃ h₄ h₅ h₆, ?_,
    fun f v h₁ h₂ h₃ ↦ ltTwoPowSelfBasis germCondition_2 memSized hexpImpl aevalEqEvalEval optionEquivLeftInjective
      germCondition_4 sizeOneLeTwoPow elimMapZero F 𝒢 a X L f v h₁ h₂ h₃, ?_⟩
  · intro f hR hf
    have hX : 1 ≤ X := le_trans (by norm_num) hR.2.2.1
    have hNeInProof := optionEquivLeftInjective F 𝒢 a X L f hR hf
    exact ⟨hNeInProof, germCondition_4 F 𝒢 X L f hX hf hNeInProof⟩
  · intro L' J hD
    refine ⟨(logNonnegHL F 𝒢 a X L L' J hD).1, fun a₁ L₁ L₁' h₁ h₂ h₃ ↦
      ⟨fun h₄ ↦ (logNonnegHL F 𝒢 a X L L' J hD).2 a₁ L₁ L₁' h₁ h₂ h₃ h₄,
        fun k hk ↦ (sizeBoundArithmetic F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).1 hk,
        fun k hk ↦ (sizeBoundArithmetic F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).2 hk⟩⟩

end Arithmetic.V.SharpForm
