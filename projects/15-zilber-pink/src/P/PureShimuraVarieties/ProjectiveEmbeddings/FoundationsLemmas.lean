import P.PureShimuraVarieties.ProjectiveEmbeddings.MvPolynomialDistinct
import P.PureShimuraVarieties.ProjectiveEmbeddings.SumMemMap
import P.PureShimuraVarieties.ProjectiveEmbeddings.TotalDegreeEqAeval

theorem PureShimura.ProjectiveEmbedding.mkHu_2 (v : PureShimura.ProjectiveEmbedding.padicAlgCl) (cn : PureShimura.AutomorphicForms.BasisAevalIdentityCondition) (valuationEqMatrix : PureShimura.H.BaseExpCondition) (mkHu : PureShimura.F.CardMvPolynomialCondition) (s : Nonempty PureShimura.EvenAevalIdentityValuationData) : PureShimura.AlgOfSizeQuotOfSizeCondition :=
  PureShimura.ProjectiveEmbedding.mvPolynomialDistinct v (PureShimura.ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory.sumMemMap v.lv v.fr v.ho) (PureShimura.ProjectiveEmbedding.repEqZero.totalDegreeEqAeval v cn valuationEqMatrix mkHu s)
