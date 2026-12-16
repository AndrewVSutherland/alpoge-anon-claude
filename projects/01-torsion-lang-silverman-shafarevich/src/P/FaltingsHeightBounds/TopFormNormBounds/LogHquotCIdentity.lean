module
public import P.FaltingsHeightBounds.TopFormNormBounds.ERealCoeLeCoeIff
public import P.FaltingsHeightBounds.TopFormNormBounds.DetNormIdentity
public import P.FaltingsHeightBounds.TopFormNormBounds.IsFractionRingEqOrNe
public import P.FaltingsHeightBounds.TopFormNormBounds.HformDifferentiable
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.TopFormNormBounds.IntermediateFieldInclusion
public import P.FaltingsHeightBounds.TopFormNormBounds.TopFormModelSmulAssoc
public import P.FaltingsHeightBounds.TopFormNormBounds.ValuationMembershipValuation
public import P.FaltingsHeightBounds.TopFormNormBounds.ValuationUniformSpace
public import P.FaltingsHeightBounds.TopFormNormBounds.CharZeroCharZeroOfInjectiveAlgebra2
public import P.FaltingsHeightBounds.TopFormNormBounds.NonnegativeGtIsIntegral
public import P.FaltingsHeightBounds.TopFormNormBounds.UnfoldIntermediateField
public import P.FaltingsHeightBounds.TopFormNormBounds.LeAntisymm
public import P.FaltingsHeightBounds.HeightConjectureDefs.AlgebraicClosureIntermediateField
public import P.FaltingsHeightBounds.TopFormNormBounds.AlgebraMap
public import P.FaltingsHeightBounds.TopFormNormBounds.PrimeCharZero
public import P.FaltingsHeightBounds.TopFormNormBounds.LogHeightEqLogMulHeightLogPow
public import P.FaltingsHeightBounds.TopFormNormBounds.KL
public import P.FaltingsHeightBounds.TopFormNormBounds.MvPolynomialAlgebraMap
public import P.FaltingsHeightBounds.TopFormNormBounds.HquotCIdentity
public import P.FaltingsHeightBounds.TopFormNormBounds.CharZeroIntermediateField
public import P.FaltingsHeightBounds.TopFormNormBounds.CharZeroCharZeroOfInjectiveAlgebra
public import P.FaltingsHeightBounds.TopFormNormBounds.IdealIdentityMvPolynomial
public import P.FaltingsHeightBounds.TopFormNormBounds.HrankIntermediateField
public import P.FaltingsHeightBounds.TopFormNormBounds.HformHw
public import P.FaltingsHeightBounds.TopFormNormBounds.HrankDerivationIdentity
public import P.FaltingsHeightBounds.TopFormNormBounds.UnfoldTopFormModel
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap
public import P.FaltingsHeightBounds.TopFormNormBounds.HNCastNeZero
public import P.FaltingsHeightBounds.TopFormNormBounds.HagreeEqOn
public import P.FaltingsHeightBounds.HeightConjectureDefs.IntermediateFieldDifferentiable

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem logHquotCIdentity (hIn : ArithmeticAbelianHeightsCondition_22)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), MatrixSiegelCondition_14 g M hM)
    (hBC : NumberFieldIsCompositumCondition_2) : MatrixSiegelCondition_87 :=
  logInProof_99 hIn lamBoundAlgebraMap hformDifferentiable
    hagreeEqOn intermediateFieldDifferentiable hquotCIdentity charZeroIntermediateField
    valuationMembershipValuation algebraicClosureIntermediateField
    (hrankHcase valuationUniformSpace charZeroCharZeroOfInjectiveAlgebra_5
      algebraMapInProof_23 nonnegativeGtIsIntegral
      leAntisymmInProof arithmeticAbelianHeights_22
      intermediateFieldInclusion primeCharZero
      unfoldIntermediateField charZeroCharZeroOfInjectiveAlgebra_3 hrankIntermediateField
      hrankDerivationIdentity)
    lKInProof topFormModelSmulAssoc hformHw
    unfoldTopFormModel isFractionRingEqOrNe mvPolynomialAlgebraMap
    detNormIdentity hNCastNeZero idealIdentityMvPolynomial logHeightEqLogMulHeightLogPow hAlg hBC

end Arithmetic.AbelianHeights
