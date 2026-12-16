module
public import P.ThetaNullHeights.SizedThetaPresentations.ExistsSmallOfNatLe
public import P.ThetaNullHeights.SizedThetaPresentations.MvPolynomialInductionOn
public import P.ThetaNullHeights.SizedThetaPresentations.RingHomKer4
public import P.ThetaNullHeights.SizedThetaPresentations.MvPolynomialInductionOn2
public import P.ThetaNullHeights.SizedThetaPresentations.HclearHunit
public import P.ThetaNullHeights.SizedThetaPresentations.HclearLeAntisymm
public import P.ThetaNullHeights.SizedThetaPresentations.ArithmeticAbelianHeights
public import P.ThetaNullHeights.SizedThetaPresentations.SpecialiseMvPolynomial
public import P.ThetaNullHeights.SizedThetaPresentations.HstepHstepMat

@[expose] public section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra

theorem hclearHunit_3 {G G' : ℕ → ℕ} (lamTop : ClosedConditionDimCondition 1 G G')
    (existsSmall_2 : MatrixMvPolynomialCondition_14 G) (hR : SpecialLinearGroupData G) : LinearOrderFamCondition_2 G' :=
  hmonoLeRfl
    (hclearHunit_2 mvPolynomialInductionOn_9 ringHomKer_17)
    (hclearLeAntisymm mvPolynomialInductionOn_9) arithmeticAbelianHeights_202
    (specialiseMvPolynomial mvPolynomialInductionOn_7) hstepHstepMat
    lamTop existsSmall_2 hR

theorem hclearHunit (G G' : ℕ → ℕ) (lamTop : ClosedConditionDimCondition 1 G G')
    (h : PairFilterLogUpdateCommData G ∧ CharZeroIntermediateFieldCondition_2 G ∧ CharZeroDerivationCondition G) : LinearOrderFamCondition_2 G' :=
  hclearHunit_3 lamTop h.2.1.2.2.2.2.2.1 h.2.2.1

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
