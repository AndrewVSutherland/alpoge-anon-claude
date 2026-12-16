import P.MumfordTateHeights.EffectiveLieBounds.PjTgt
import P.MumfordTateHeights.EffectiveLieBounds.MvPolynomialTotalDegreeCondition
import P.MumfordTateHeights.EffectiveLieBounds.InsFib
import P.MumfordTateHeights.EffectiveLieBounds.HTZpowMem
import P.MumfordTateHeights.EffectiveLieBounds.HTZeroLeTwo
import P.MumfordTateHeights.EffectiveLieBounds.TupleSort
import P.MumfordTateHeights.EffectiveLieBounds.ProdIdentity
import P.MumfordTateHeights.EffectiveLieBounds.PolyToR
import P.MumfordTateHeights.EffectiveLieBounds.RedExistsPoly
import P.MumfordTateHeights.EffectiveLieBounds.ContinuousLinearMapProj
import P.MumfordTateHeights.EffectiveLieBounds.BinaryPolynomialCardFactorial
import P.MumfordTateHeights.EffectiveLieBounds.FromBlocksIdentity
import P.MumfordTateHeights.EffectiveLieBounds.BlockDiagonalNegCast
import P.MumfordTateHeights.EffectiveLieBounds.FderivEqAdd
import P.MumfordTateHeights.EffectiveLieBounds.ResidualByPow
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem betaSubmodule (E : Ext) (h0 : submoduleField) (h1 : PolynomialMonicCondition) (grpOverEqSpan : OnePointCenterInvariantCondition) (tr : ThetaGaloisOrbits.FlipClosedCondition) (subIsSymm : ThetaValueBounds.numberFieldInProof) (nz : ThetaValueBounds.MatrixIntermediateFieldCondition_7) : MatrixSubmoduleMatrixCondition :=
  hPowIdentity_8.beta nz E h0 h1 grpOverEqSpan (continuousLinearMapProj E.fr.hL1Impl) (ThetaGaloisOrbits.K.submoduleInProof_497 E tr subIsSymm) (ThetaGaloisOrbits.K.elimCard_10 E) (ThetaGaloisOrbits.K.submoduleInProof_393 E)
theorem prodIdentityPolyConst (E : Ext) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) (hCardBound_3 : LieCondition) (g2 : TUCondition) (h0 : submoduleField) (h1 : PolynomialMonicCondition) (grpOverEqSpan : OnePointCenterInvariantCondition) (tr : ThetaGaloisOrbits.FlipClosedCondition) (subIsSymm : ThetaValueBounds.numberFieldInProof)
    (b : MatrixSubmoduleMatrixCondition) : NumberFieldSubCondition :=
  have morSubalgebraEndGt := prodIdentity_33 E hCardBound_3 intermediateFieldTsumMulTsumOf lowOneApply
  goodSupportedBound E g2 h0 (polyConst_2 E hCardBound_3 (polyConst E)) (matrixConst E (binaryPolynomialCardFactorial E) (continuousLinearMapProj E.fr.hL1Impl) (redExistsPoly E) (hPowIdentity_8.elimCard_8 E)) morSubalgebraEndGt
    (frameMatrixIdentity modelInProof_5 hCardBound_3 E cardPoly lowOneApply morSubalgebraEndGt (ThetaGaloisOrbits.G.comapInProof_3 ⟨E.fr.hL1Impl, E.fr.hL2, E.matrixIdentity_5.1, E.matrixIdentity_5.2.1, E.matrixIdentity_5.2.2.1, E.matrixIdentity_5.2.2.2.1,
      E.matrixIdentity_5.2.2.2.2.1, E.matrixIdentity_5.2.2.2.2.2.1, modelInProof_5, hCardBound_3⟩ E.fr.frameInProof_5))
    (hPowIdentity_8.aevalIdentity_28 E h0 h1 grpOverEqSpan (ThetaGaloisOrbits.K.submoduleInProof_497 E tr subIsSymm) (ThetaGaloisOrbits.K.elimCard_10 E) (ThetaGaloisOrbits.K.submoduleInProof_393 E)) (ProjectivizationRepTheory.betaDvdMulLeft E h0 h1 (binaryPolynomialCardFactorial E) morSubalgebraEndGt b)
    (insFib E modelInProof_5 hCardBound_3 lowOneApply morSubalgebraEndGt)
end OptimalSubvarieties.EffectiveLieBounds
