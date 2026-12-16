import P.SerreUniformityBounds.PeriodLatticeEstimates.DegreeBound
import P.EllipticGaloisImages.LargeImageFrames.Prime
import P.EllipticGaloisImages.NonSplitCartan.HlengthDet
import P.EllipticGaloisImages.NonSplitCartan.DiscrNatAbs
import P.EllipticGaloisImages.NonSplitCartan.DetDistinctZMod
import P.EllipticGaloisImages.NonSplitCartan.FieldIdentity
import P.EllipticGaloisImages.NonSplitCartan.HdiscValuationExistsUniformizer
import P.EllipticGaloisImages.NonSplitCartan.HjXIdentity
import P.EllipticGaloisImages.LargeImageFrames.HcompGPrime
import P.EllipticGaloisImages.NonSplitCartan.HltFinrank

namespace Arithmetic.SubTranscendentalCondition.ToBlocksCondition

open Corollaries.LargeModPImage

theorem degreeBoundInProof_6 (B : ℕ → ℕ) (hB : NumberFieldWeierstrassCurveCondition_2 B) : NumberFieldWeierstrassCurveCondition_47 (degreeBoundImpl B) :=
  degreeBoundInProof_7 primeInProof_21 discrNatAbs_2 hltFinrank
    hlengthDet detDistinctZMod fieldIdentity_7 hjXIdentity hdiscValuationExistsUniformizer
    hcompGPrime B hB

end Arithmetic.SubTranscendentalCondition.ToBlocksCondition
