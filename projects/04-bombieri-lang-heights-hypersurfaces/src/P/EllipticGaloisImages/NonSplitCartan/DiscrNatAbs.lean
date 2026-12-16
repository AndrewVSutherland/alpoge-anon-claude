module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.NonSplitCartan.PadicValNatLeFinrank2
public import P.EllipticGaloisImages.NonSplitCartan.LogBound

@[expose] public section

namespace Corollaries.LargeModPImage

open NumberField Module Real

theorem discrNatAbs_2 : NumberFieldLogCondition_16 := by
  intro F _ _
  have hN : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
  have key := logBound_259 hN fun l hl => by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact padicValNatLeFinrank_2 hl
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  exact key

end Corollaries.LargeModPImage
