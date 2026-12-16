import P.NumberFieldHouses.SlopeTwoReduction.UseExt
import P.NumberFieldHouses.SlopeTwoReduction.SlopeTwoWithCondition
import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm

structure ConductorElementArchElementData : Prop where
  ring : ArithmeticAllDegreesFormCondition_7
  hValueEqZero_4 : NumberFieldDifferentIdealCondition_3
  conductor : NumberFieldSurjectiveCondition
  mvPolynomialNorm : ArithmeticAllDegreesFormCondition_83
  element : ArithmeticFlatCondition_8
  arch : ArithmeticFlatCondition_4
  place : ArithmeticFlatCondition_5
  inlDerivative : ArithmeticFlatCondition_10
  elementInProof : ArithmeticFlatCondition_7
  values : ArithmeticFlatCondition_3
  identity : PrimeMvPolynomialCondition_35
  grpOver : PrimeMvPolynomialCondition_9
  formula : ArithmeticFlatCondition

theorem formulaElement (h : ConductorElementArchElementData) (hc : NumberFieldFractionalIdealCondition_2) (hb : NumberFieldFractionalIdealCondition) (hr : NumberFieldInfinitePlaceCondition) :
    IdealMvPolynomialCondition_21 :=
  h.formula (h.elementInProof (h.element (h.mvPolynomialNorm h.hValueEqZero_4 h.conductor) hb) (h.arch hc) (h.place hb hr))
    (h.values h.ring (h.inlDerivative hc)) h.identity h.grpOver

namespace SlopeTwoReduction
structure BirationalData : Prop where
  two : KaehlerDifferentialCondition
  loc : ArithmeticAllDegreesFormCondition_79
  second : PrimeDepCondition_10
  mulMemOfReal : SymbolCondition
  classesTable : CardConditionCondition
  mono : PrimeMvPolynomialCondition_32
  step : ArithmeticFixedDegreeCondition_4
  formsImpl : ModelAlgIccCondition
  base : ArithmeticCondition_30
  choice : ModelNumberFieldCondition
  finrankCastPos : SubmonoidConditionCondition_2
  finite : FactorialOrderCondition_2
  infinite : FactorialOrderCondition_3
  sumsImpl : NumberFieldHeightOneSpectrum_6
  cover : FactorialOrderCondition
  slope : SlopeTwoWithCondition

theorem slopeTwoWithGtPow (h : ConductorElementArchElementData) (s : BirationalData) (hc : NumberFieldFractionalIdealCondition_2) (hb : NumberFieldFractionalIdealCondition) (hr : NumberFieldInfinitePlaceCondition)
    {E : ℕ} {B : ℕ → ℕ → ℕ} (hE : 2 ≤ E) (hB : ∀ a, 2 ≤ a → NumberFieldCardCondition_8 E 2 a (B a)) :
    SlopeTwoWith (cellInProof_3 fun a => arithmeticFlat (B (5 * a ^ 2))) E :=
  have loc := s.loc h.hValueEqZero_4
  s.slope h.grpOver (s.base hb)
    (s.cover s.two loc s.choice (s.finite h.ring s.two loc (s.finrankCastPos hc)) (s.infinite h.ring s.two loc hb) s.sumsImpl
      s.formsImpl (s.step s.second) s.mono)
    (s.classesTable s.second (s.mulMemOfReal s.second)) E _ hE fun a ha =>
      formulaElement h hc hb hr E 2 a _ two_pos ha (hB _ (by nlinarith))
end SlopeTwoReduction

end Arithmetic.Flat
