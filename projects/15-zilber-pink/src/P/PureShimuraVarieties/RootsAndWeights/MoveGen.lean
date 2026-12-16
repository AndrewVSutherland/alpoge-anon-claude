import P.PureShimuraVarieties.RootsAndWeights.Submatrix
import P.PureShimuraVarieties.RootsAndWeights.AevalIdentity
import P.PureShimuraVarieties.RootsAndWeights.MaxLeRange2
import P.PureShimuraVarieties.RootsAndWeights.MvPolynomialEqAeval
import P.PureShimuraVarieties.RootsAndWeights.IntermediateFieldGt
import P.PureShimuraVarieties.RootsAndWeights.AevalEqRange
import P.PureShimuraVarieties.RootsAndWeights.MatrixContainsSpecialLinear
import P.PureShimuraVarieties.RootsAndWeights.SubfieldMem
import P.PureShimuraVarieties.RootsAndWeights.SubmoduleCanonicalHeights
import P.PureShimuraVarieties.RootsAndWeights.RankMulEqRightOfDetNeZeroRankMulEqLeftOfDetNeZero
import P.PureShimuraVarieties.RootsAndWeights.AevalIdentity2
import P.PureShimuraVarieties.RootsAndWeights.Step

namespace PureShimura.MinusculeWeights
theorem moveMvPolynomial (a : SiegelModularVarieties.F.SubfieldCountableCondition_2) : ContainsSpecialLinearMatrixCondition_11 := aevalIdentityPsi PureShimura.LT.A.move PureShimura.MinusculeWeights.T.mvPolynomialEqAeval_3 mvPolynomialInProof_3 aevalIdentity_12 maxLeRange (S.matrixContainsSpecialLinear mvPolynomialInProof_3) (LT.A.aevalEqRange a) (LT.A.intermediateFieldGt a)
  (S.subfieldMem (LT.A.cenImpl a) (LT.A.aevalEqRange a)) S.submoduleCanonicalHeights S.gen S.aevalIdentity
theorem moveInProof_6 (a : SiegelModularVarieties.F.SubfieldCountableCondition_2) : InvariantKernel.PtsFullCondition := matrixEqCard (moveMvPolynomial a)
end PureShimura.MinusculeWeights
