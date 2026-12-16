import P.SiegelModularVarieties.PureShimuraAssembly.TopLie
import P.PureShimuraBounds.AlgebraicPointConditions.AbcStatementUniform
import P.PureShimuraBounds.AlgebraicPointConditions.Restrict2
import P.PureShimuraBounds.AlgebraicPointConditions.CutClosed
import P.PureShimuraBounds.AlgebraicPointConditions.Forms
import P.PureShimuraBounds.AlgebraicPointConditions.FinrankBaseLeRfl
import P.PureShimuraBounds.AlgebraicPointConditions.DerivationEqTop

set_option autoImplicit false
namespace PureShimuraBounds.F.ForAllDataInProof
open PureShimuraProof
variable (o : AllData)
include o
theorem tendstoAtTop : SubMembershipIsLeastCondition := PureShimura.TorCondition.M.mulIdentitySubmoduleSubmodule (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (submoduleMatrixCanonicalHeights o)
theorem spanIff : ClosedCastCondition := PureShimura.SubmoduleCondition_4.M.replaceBall (lieLieTheor o) (lieHcMin_2 o) (lieTheor o) (lieLieTheor_3 o) (submoduleMatrixCanonicalHeights o) (submoduleMatrixSubringLie o) (submoduleMatrix_34 o)
  (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (submoduleMatrix_29 o) (tendstoAtTop o) (submoduleConditionLieTheor o)
theorem existsEncArr : IntermediateFieldAdjoinCondition_11 := NcardLeNcardElimNoneTheory.redIdx (canonicalHeights_7 o) (lieTheorSubring o) (mvPolynomialInProof_79 o)
theorem aevalIdentity_2 : IntermediateFieldAdjoinCondition_6 := PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.replaceBase (powerSeriesCoefficientNorm o) (subgroupInProof_33 o) (canonicalHeights_7 o) (lieHcMin_2 o) (lieHcMin o) (lieHcMin_3 o)
  (findFindLie o) (tendstoAtTop o) (mvPolynomialInProof_48 o) (existsEncArr o) (submoduleMatrixCanonicalHeights o) (subgroupZModSubgroup o)
theorem rangeIdentity_2 : SiegelOptimalBounds.SubmoduleCondition_4.K.subgroupRingAut := ⟨allDataHcomapRange o, powerSeriesCoefficientNorm o, submoduleMatrix_34 o, submoduleMatrixHselfUnfold_2 o, subgroupInProof_33 o, submoduleMatrixHselfUnfold o, submoduleMatrix_29 o, binaryPolynomial_2 o, subIff_13 o, submoduleMatrixBinaryPolynomial_2 o, submoduleMatrix_44 o⟩
theorem finrankIdentity : SequenceOfBlowupsSubmoduleCondition := fieldIdentity (rangeIdentity_2 o) (canonicalHeights_7 o) (lieHcMin o) (mvPolynomialCanonicalHeights o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o)
  (mvPolynomialInProof_69 o) (PureShimura.SubmoduleCondition_4.M.cutClosed (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin_2 o) (submoduleMatrixCanonicalHeights o) (tendstoAtTop o) (spanIff o))
theorem distBound_5 : SubMembershipIsAlgebraicCondition := addSubgroupLam.subgroupFintype (countInProof_5 o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (lieTheorHsRange o) (hsRangeCountCount o) (hsRangeCountCount_2 o)
  (subringCount o)
theorem ofRealIdentity (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.ToRCondition S := subgroupZModSubIff o S (topSubgroupTop o S) (subgroupSubalgebraSpanBound o S) (subgroupZModFindLie o S)
theorem detNeAlgebraMap (minpolyIdentity : AlgebraicNumbersIsAlgebraicCondition) : UniformImpl := Nonempty.elim (subgroupSubalgebraSubring o) fun S =>
  abcStatementUniform (finrankIdentity o) (existsEncArr o) (findLie o) (aevalIdentity_2 o) (NcardLeNcardElimNoneTheory.finrankBaseLeRfl (hcoordEach_3 o) (tendstoAtTop o)) (distBound_5 o) minpolyIdentity (ofRealIdentity o S)
theorem minpolyIdentity : AlgebraicNumbersIsAlgebraicCondition := derivationEqTop (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_75 o) (mvPolynomialInProof_68 o)
omit o in
theorem iocLeB (h : DedekindZetaIsArithFrobAtTheory_2.KeepCondition) : UniformImpl := detNeAlgebraMap ⟨h.valuationSubringValuation, h.ch⟩ (minpolyIdentity ⟨h.valuationSubringValuation, h.ch⟩)
end PureShimuraBounds.F.ForAllDataInProof
