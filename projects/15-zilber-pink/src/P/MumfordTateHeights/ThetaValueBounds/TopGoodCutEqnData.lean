import P.MumfordTateHeights.ThetaValueBounds.CastAddHomLinearEquiv
import P.MumfordTateHeights.ThetaValueBounds.BetaTriMem
import P.MumfordTateHeights.ThetaValueBounds.TgtNatAdd

set_option autoImplicit false
namespace OptimalSubvarieties.ThetaValueBounds
open OptimalSubvarieties.ThetaGaloisOrbits

structure TopGoodCutEqnData : Prop where
  h0 : submoduleField
  h1 : PolynomialMonicCondition
  n1 : submoduleMatrix
  n2Impl : submoduleMatrix_16
  nz : MatrixIntermediateFieldCondition_7
  p1 : colIdentityMemValuationSubring
  primrecGtPair : ModelSpecCondition
  rel : MvPolynomialCardCondition
  q1Impl : IsNoetherianRingIsAlgebraicCondition
  q3Impl : MatrixIntermediateFieldCondition_4
  betaInProof_2 : NumberFieldFinrankCondition_105
  grpOverEqSpan : OnePointCenterInvariantCondition
  detEqFromCols : IdealInjectiveCondition
  pt : SubmoduleCondition_6
  dg : SubalgebraFinrankCondition
  c1 : MvPolynomialAlgebraicNumbers
  c2 : C2Impl
  betaInProof_3 : SubmoduleSubringCondition_5
  beta : ThetaValueBounds.MatrixSubmoduleMatrixCondition

theorem betaTriMem (x : Ext) (h : TopGoodCutEqnData) : SubringNumberFieldCondition_2 :=
  betaTriMem_2 x h.h0 h.h1 h.betaInProof_2 h.beta h.c2 (existsUnivFilter x) (triMem x) h.betaInProof_3 (matrixIdentityPderivGt_2 x h.h0 h.h1 h.n1 h.grpOverEqSpan h.detEqFromCols h.pt h.dg
    (pderivGt h.h0 h.h1 h.n1 h.n2Impl h.nz h.primrecGtPair (q2Impl h.h1 h.p1 h.q1Impl) h.q3Impl h.rel) (addBoundFrameSubmonoid_2 x) (vMemSubgroup x) h.c1)

theorem extConditionTriMem (x : Ext) : SubFinrankCondition := extCondition x (triMem x)

end OptimalSubvarieties.ThetaValueBounds
