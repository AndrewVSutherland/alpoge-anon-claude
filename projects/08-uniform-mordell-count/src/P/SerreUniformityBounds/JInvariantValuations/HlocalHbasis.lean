module
public import P.SerreUniformityBounds.JInvariantValuations.ModularArithmeticLemmas
public import P.SerreUniformityBounds.JInvariantValuations.ImLmEqReLm
public import P.SerreUniformityBounds.JInvariantValuations.MulIdentityZMod
public import P.SerreUniformityBounds.JInvariantValuations.HcommPowTwo
public import P.SerreUniformityBounds.JInvariantValuations.PrimeHprod
public import P.SerreUniformityBounds.JInvariantValuations.LogBoundOneLt
public import P.SerreUniformityBounds.JInvariantValuations.XRepAffine
public import P.SerreUniformityBounds.JInvariantValuations.HfactPrime

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries

theorem hlocalHbasis : CorollariesCondition_67 :=
  fun hlocal hbasis baseChangeInProof_6 hlocalHbasis_2 hLtInProof_10 qParamInProof_6 hlocalHbasis_3 =>
    jInvInProof
      (primeHprod hlocal hbasis (hbasisAlgebraicClosure hbasis) mulIdentityZMod)
      logBoundOneLt
      (hfactPrime (primeCastNeZero_3 hbasis baseChangeInProof_6)
        (hbasisAlgebraicClosure hbasis) hcommPowTwo hlocalHbasis_2 hLtInProof_10 qParamInProof_6 hlocalHbasis_3)

end Arithmetic.Variants.ModularFormHeights
