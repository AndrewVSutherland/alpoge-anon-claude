module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
import P.EllipticGaloisImages.LargeImageFrames.JInvDistinct
import P.EllipticGaloisImages.LargeImageFrames.ExistsNumberField
import P.EllipticGaloisImages.LargeImageFrames.Frame2

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem fieldIdentity_7 : FrameCondition_3 := by
  intro F _ _ W p _ _ h
  obtain ⟨hΔ, hValueNonneg_31, -, hN⟩ := h
  obtain ⟨L, _, _, ⟨f⟩⟩ := existsNumberField_8 W p hΔ
  exact ⟨L, inferInstance, inferInstance,
    f.frameInProof_64 ⟨jInvNeZero hΔ hValueNonneg_31, jInvDistinct hΔ hValueNonneg_31⟩ hN⟩

end Corollaries.LargeModPImage
