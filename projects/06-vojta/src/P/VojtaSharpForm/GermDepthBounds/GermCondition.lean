module
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition
public import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm

theorem germCondition_2 : GermCondition_10 := fun _ _ 𝒢 _ _ _ _ _ hX ecInProof_2 hL h =>
  𝒢.sizedInProof_2 hX ecInProof_2 hL h

end Arithmetic.V.SharpForm
