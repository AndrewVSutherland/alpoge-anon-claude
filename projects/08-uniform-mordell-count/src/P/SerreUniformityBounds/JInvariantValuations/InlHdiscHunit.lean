module
public import P.SerreUniformityBounds.JInvariantValuations.CastNeZeroFinrank
public import P.SerreUniformityBounds.JInvariantValuations.HdiscHunit
public import P.SerreUniformityBounds.JInvariantValuations.OutPos
public import P.SerreUniformityBounds.JInvariantValuations.AsIdeal
public import P.SerreUniformityBounds.JInvariantValuations.HeightOneSpectrumLog
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariants
public import P.SerreUniformityBounds.JInvariantValuations.LogLogLeLog
public import P.SerreUniformityBounds.JInvariantValuations.HdescHeightOneSpectrum

@[expose] public section

namespace Corollaries

open Arithmetic.Variants.ModularFormHeights

theorem inlHdiscHunit : CorollariesCondition_44 :=
  inlInProof_35 castNeZeroFinrank hdiscHunit outPos asIdealInProof_2 heightOneSpectrumLog_4
    (logLogLeLog arithmeticVariants_21)

end Corollaries
