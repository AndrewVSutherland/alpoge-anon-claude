import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.SpecialClosureComplexity.AdicGaloisRepresentations.PrimeIntermediateFieldCondition

set_option autoImplicit false
namespace PureShimura.SpecialClosureComplexity
variable (S : EvenAevalIdentityValuationData)
def ExtFullConditionCondition : Prop := Ext S → AevalIdentitySubmoduleSubmodule → EncArrCondition → PrimeIntermediateFieldCondition → PrimeIntermediateFieldCondition_3 S → SubalgebraPrimeCondition_2 S
theorem subalgebraInProof_122 (x : Ext S) (ty : AevalIdentitySubmoduleSubmodule) (polynomialMvPolynomial : SubalgebraValuationPrimesCondition S) (is : ContainsSpecialLinearCardCondition_2 S) (rk : SubalgebraPrimeCondition_2 S) (co : SubringPullCondition) (en : SubmoduleCoprimeCondition S) (pa : ExtSubalgebraCondition_2 S) (re : ExtSubalgebraCondition S)
    (a : GaloisRepresentations.ExtArtinLSeriesCondition S) (b : GaloisRepresentations.ExtArtinLSeriesCondition_2 S) (c : GaloisRepresentations.CasesZeroCondition S) (d : GaloisRepresentations.IsProbabilityMeasureCondition S) (e : GaloisRepresentations.ArtinLSeriesCondition_6 S) (f : GaloisRepresentations.ArtinLSeriesCondition_8 S) (g : GaloisRepresentations.ArtinLSeriesCondition_10 S)
    (h : GaloisRepresentations.CoefficientNormFamCondition_2 S) (i : GaloisRepresentations.ExtSubalgebraCondition_3 S) : E.subalgebraInProof_25 S :=
  have j := GaloisRepresentations.algebraicIndependentAlgebraic S a b c d e f g h i x rk ty
  re x ty polynomialMvPolynomial j.1 (pa is j.2 co en)
end PureShimura.SpecialClosureComplexity
