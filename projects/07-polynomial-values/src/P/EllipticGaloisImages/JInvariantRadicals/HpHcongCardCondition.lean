module
public import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition

@[expose] public section

namespace Corollaries

theorem hpFinrank_2 (c γ : ℕ) (hO : NumberFieldWeierstrassCurveCondition_16 c γ) :
    NumberFieldWeierstrassCurveCondition_44 c γ :=
  hpFinrank c γ hO logBound_180 primeHdiagPosHA

theorem hpHcongCardCondition (c γ : ℕ) (hO : NumberFieldWeierstrassCurveCondition_16 c γ)
    (hE : NumberFieldWeierstrassCurveCondition_30 c γ) : NumberFieldWeierstrassCurveCondition_50 c γ :=
  hpHcong c γ hO hE corollariesInProof_124 logBound_180
    primeHdiagPosHA posHACardCondition cardCondition_31
    himageImage

end Corollaries
