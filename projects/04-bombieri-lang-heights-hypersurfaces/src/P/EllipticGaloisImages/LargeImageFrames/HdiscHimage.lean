module
public import P.EllipticGaloisImages.LargeImageFrames.HLeLog
public import P.EllipticGaloisImages.LargeImageFrames.LtTransRpowPosOfPos

@[expose] public section

namespace Corollaries.LargeModPImage

open Real

theorem hdiscHimage {p A d h P R D : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A)
    (hp : A ^ 600 < p) (hh : 0 ≤ h) (carrierInProof_15 : h + 1 ≤ 3600 * (1 + A * (1 + D)) * log p)
    (hdisc : D ≤ d * R + d ^ 2 * log d)
    (isDedekindDomainHeightOneSpectrum_8 : R ≤ log (6 * p) + d * P + 2 * d ^ 2 * log p +
      10 ^ 33 * d ^ 6 * (h + log p ^ 3) / p ^ (1 / 4 : ℝ))
    (valuationWithZero_4 : P ≤ 2 / (p + 1) * h + 80) (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False :=
  ltTransRpowPosOfPos hd hA hp hh (hLeLog hd hA hp hh carrierInProof_15 hdisc isDedekindDomainHeightOneSpectrum_8 valuationWithZero_4) himage

end Corollaries.LargeModPImage
