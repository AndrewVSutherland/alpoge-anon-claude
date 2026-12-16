module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.TraceBoundOut
public import P.EllipticGaloisImages.LargeImageFrames.Corollaries
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RedHequiv
public import P.EllipticGaloisImages.QExpansionPrinciple.ModularForm
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.Corollaries
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.CountIdentity
public import P.EllipticGaloisImages.WeilRepresentationForms.ArithmeticFunction
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.HnormHouseIdentity
public import P.EllipticGaloisImages.JInvariantRadicals.LogBound
public import P.EllipticGaloisImages.LargeImageFrames.CorollariesSumCongr
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries
public import P.EllipticGaloisImages.TorsionQExpansions.CardCondition
public import P.EllipticGaloisImages.JInvariantRadicals.HpHcong
public import P.EllipticGaloisImages.JInvariantRadicals.HclosureHp
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RelativeInequalityAtMaxLogCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.PosPole
public import P.EllipticGaloisImages.JInvariantRadicals.CorollariesCondition
public import P.EllipticGaloisImages.JInvariantRadicals.Corollaries
public import P.EllipticGaloisImages.JInvariantRadicals.MapSumCoeffCMul
public import P.EllipticGaloisImages.FrickeFunctions.MapSubMaxLe
public import P.EllipticGaloisImages.ProductFormula.WeierstrassCurveForallFinTwo
public import P.EllipticGaloisImages.IsogenyMultipliers.EqOrNeIsAlgebraicZero
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassCurveMap
public import P.EllipticGaloisImages.IsogenyMultipliers.HcongNotForall
public import P.EllipticGaloisImages.LatticeIsogenies.HimageImage
public import P.EllipticGaloisImages.WeierstrassAffinePoints.FinrankFinrankPos
public import P.EllipticGaloisImages.WithoutComplexMultiplication.HevenLatticeHsurjLattice
public import P.EllipticGaloisImages.NonSplitCartan.PosHA
public import P.EllipticGaloisImages.WeilRepresentationForms.FiniteDimensionalFiniteDimensional
public import P.EllipticGaloisImages.TorsionQExpansions.UnivFilter
public import P.EllipticGaloisImages.TorsionQExpansions.ZModCard
public import P.EllipticGaloisImages.WithoutComplexMultiplication.PrimeOut
public import P.EllipticGaloisImages.KroneckerCongruences.DvdMulLeftZMod
public import P.EllipticGaloisImages.TorsionQExpansions.OutPrimeHabHprod
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationLinearCombination
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.PrimeHdiag
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.PrimeHbasis

@[expose] public section

namespace Corollaries

theorem cardCondition_2 : CorollariesCondition ∧ AnalyticOrderAtOfComplexCondition ∧ ModularGroupLogCondition ∧ PeriodPairCondition ∧ CorollariesCondition_7 ∧ CardCondition_13 :=
  cardCondition_14

theorem univFilterModularForm : SubringMulActionCondition :=
  univFilter_11 modularFormInProof_3

theorem cardCondition_4 : PrimeZModCondition_13 ∧ PrimeZModCondition_2 ∧ PrimeZModCondition ∧ PrimeZModCondition_5 ∧ PrimeZModCondition_4 ∧
    PrimeZModCondition_3 ∧ PrimeZModCondition_7 :=
  outPrimeHabHprod univFilterModularForm cardCondition_2.1 cardCondition_2.2.2.2.1

theorem cardCondition_40 : DenCofCondition :=
  finiteDimensionalFiniteDimensional corollariesInProof_39 cardCondition_4.2.1 cardCondition_4.2.2.1 cardCondition_4.2.2.2.1
    cardCondition_4.2.2.2.2.2.1 cardCondition_2.2.2.2.1 cardCondition_4.2.2.2.2.1 cardCondition_2.1 cardCondition_2.2.1
    corollariesInProof_119

theorem posPoleCardCondition : PrimeZModCondition_14 :=
  posPole corollariesInProof_39 cardCondition_2.1 cardCondition_2.2.1 cardCondition_2.2.2.2.2.2
    redHequiv countIdentity corollariesSumCongr
    arithmeticFunction_2 cardCondition_2.2.2.1

theorem cardCondition_46 : RealCondition := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h⟩ := cardCondition_40 p t hp ht
  exact posPoleCardCondition p t N₀ m₀ c F hp ht h

theorem corollariesInProof_67 : WeierstrassCurvePeriodPairCondition_2 :=
  hderivHP derivWeierstrassPDerivWeierstrass

theorem cardConditionModularForm : NumberFieldMatrixInfinitePlaceData :=
  weierstrassCurveForallFinTwo cRelationLinearCombination corollariesInProof_67 hevenLatticeHsurjLattice
    derivWeierstrassPDerivWeierstrass (primeOut_5 corollariesInProof_67 hevenLatticeHsurjLattice)
    cardCondition_2.2.2.2.2.1 univFilterModularForm cardCondition_4.2.1 cardCondition_4.2.2.1
    cardCondition_4.2.2.2.2.2.1 cardCondition_2.1 cardCondition_2.2.2.2.1 modularFormInProof_7

theorem cardCondition_25 : PrimeMvPolynomialCondition_6 :=
  dvdMulLeftZMod cardCondition_4.2.1 cardCondition_4.2.2.1 cardCondition_4.2.2.2.1

theorem cardCondition_31 : NumberFieldWeierstrassCurveCondition_35 :=
  hcongNotForall corollariesInProof_147 cardCondition_2.2.2.2.1 cRelationLinearCombination
    derivWeierstrassPDerivWeierstrass (finrankFinrankPos_34 hevenLatticeHsurjLattice)

theorem himageImage : NumberFieldWeierstrassCurveCondition_14 :=
  himageImage_2 cRelationLinearCombination derivWeierstrassPDerivWeierstrass

theorem primeHdiagPosHA : NumberFieldWeierstrassCurveCondition_19 :=
  primeHdiag cardConditionModularForm posHA corollariesInProof_90
    hevenLatticeHsurjLattice cardCondition_4.2.1 cardCondition_4.2.2.1 cardCondition_4.2.2.2.1
    cardCondition_4.2.2.2.2.1 cardCondition_4.2.2.2.2.2.1 univFilterModularForm zModCard
    cardCondition_2.1 cardCondition_2.2.1 cardCondition_2.2.2.2.1 cardCondition_4.2.2.2.2.2.2 mapSubMaxLe
    modularFormInProof_3 modularFormInProof_4 modularFormInProof_7
    outInProof_2 traceBoundOut cardCondition_46

theorem posHACardCondition : NumberFieldWeierstrassCurveCondition_23 :=
  primeHbasis cardConditionModularForm posHA cardCondition_4.2.1
    cardCondition_4.2.2.1 cardCondition_4.2.2.2.1 cardCondition_4.2.2.2.2.1 cardCondition_4.2.2.2.2.2.1
    univFilterModularForm zModCard cardCondition_2.1 cardCondition_2.2.1 cardCondition_2.2.2.2.1
    cardCondition_4.2.2.2.2.2.2 mapSubMaxLe modularFormInProof_3
    modularFormInProof_4 modularFormInProof_7 outInProof_2
    traceBoundOut cardCondition_46

end Corollaries
