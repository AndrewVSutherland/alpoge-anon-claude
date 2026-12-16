import P.AbcPolynomialMethod.EtaleChartSizes.IntermediateFieldInheritCramerData
import P.AbcPolynomialMethod.EtaleChartSizes.MvPolynomialQuotOfSizeConditionSplit
import P.AbcPolynomialMethod.EtaleChartSizes.DomainGtForm
import P.AbcPolynomialMethod.EtaleChartSizes.MatrixIdentity
import P.AbcPolynomialMethod.EtaleChartSizes.MvPolynomial
import P.AbcPolynomialMethod.EtaleChartSizes.EtaleCoordinatesEvalIdentity
import P.AbcPolynomialMethod.EtaleChartSizes.CardCardCongr
import P.AbcPolynomialMethod.EtaleChartSizes.UnivPiFinset
import P.AbcPolynomialMethod.EtaleChartSizes.MvPolynomialIffEval
import P.AbcPolynomialMethod.EtaleChartSizes.Transfer
import P.AbcPolynomialMethod.EtaleChartSizes.Tangent
import P.AbcPolynomialMethod.EtaleChartSizes.MvPolynomial2
import P.AbcPolynomialMethod.EtaleChartSizes.SpanHr
import P.AbcPolynomialMethod.EtaleChartSizes.ElimInl
import P.AbcPolynomialMethod.EtaleChartSizes.NumDen
import P.AbcPolynomialMethod.EtaleChartSizes.UnfoldHBdef
import P.AbcPolynomialMethod.EtaleChartSizes.HgmemSym
import P.AbcPolynomialMethod.EtaleChartSizes.ComapDomainSumElim

namespace ExplicitBounds.NumberFieldAbc.ChartSizes

theorem arithmeticOne_4 : NumberFieldAbc.FinalStage.ArithmeticRelativeFormCondition :=
  etaleValues ⟨numDen_3, numDen_2, matrixIdentity_53, hsizeCard,
    etaleCoordinatesEvalIdentity, cardCardCongr, etaleCoordinatesInjOn, hspanExistsLinearIndependent, nameIdentityName, evalIdentityTangent, hunitCard,
    spanHr, elimInl_2, numDen, unfoldHBdef,
        hrHl⟩ EffectiveFormSteps.monoAevalIff

end ExplicitBounds.NumberFieldAbc.ChartSizes
