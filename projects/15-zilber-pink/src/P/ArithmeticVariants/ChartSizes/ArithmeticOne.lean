import P.ArithmeticVariants.ChartSizes.MvPolynomialIffEval
import P.ArithmeticVariants.ChartSizes.MvPolynomial
import P.ArithmeticVariants.ChartSizes.Transfer
import P.ArithmeticVariants.ChartSizes.Tangent
import P.ArithmeticVariants.ChartSizes.MvPolynomial2
import P.ArithmeticVariants.ChartSizes.SpanHr
import P.ArithmeticVariants.ChartSizes.ElimInl
import P.ArithmeticVariants.ChartSizes.NumDen
import P.ArithmeticVariants.ChartSizes.HgmemSym
import P.ArithmeticVariants.ChartSizes.MvPolynomialQuotOfSizeConditionSplit
import P.ArithmeticVariants.ChartSizes.DomainGtForm
import P.ArithmeticVariants.ChartSizes.MatrixIdentity
import P.ArithmeticVariants.ChartSizes.EtaleCoordinatesEvalIdentity
import P.ArithmeticVariants.ChartSizes.CardCardCongr
import P.ArithmeticVariants.ChartSizes.UnivPiFinset
import P.ArithmeticVariants.ChartSizes.UnfoldHBdef

namespace Arithmetic.RelativeForm
open ModelInProof Variants.Toolkit.ChartSizes

theorem arithmeticOne_4 : ArithmeticRelativeFormCondition := fun bounded =>
  hrHl elimInl_2
    (spanHr (hsizeCard bounded matrixIdentity_53) numDen_3 etaleCoordinatesEvalIdentity cardCardCongr etaleCoordinatesInjOn) hspanExistsLinearIndependent
    etaleCoordinatesInjOn (numDen bounded numDen_2 nameIdentityName evalIdentityTangent hunitCard etaleCoordinatesEvalIdentity) unfoldHBdef bounded

end Arithmetic.RelativeForm
