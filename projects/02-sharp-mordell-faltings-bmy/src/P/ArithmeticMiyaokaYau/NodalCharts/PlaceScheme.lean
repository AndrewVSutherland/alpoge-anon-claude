import P.ArithmeticMiyaokaYau.NodalCharts.SubgroupBGt
import P.ArithmeticMiyaokaYau.NodalCharts.SzpiroConjectureSharpOverField
import P.ArithmeticMiyaokaYau.BranchFrames.BranchInt
import P.ArithmeticMiyaokaYau.GaloisStablePoints.PlaceInf
import P.ArithmeticMiyaokaYau.PlaceIntegrality.PlaceSchemeScheme
import P.ArithmeticMiyaokaYau.NodalCharts.Index
import P.ArithmeticMiyaokaYau.ResidueFieldModels.FieldToAlgebra
import P.ArithmeticMiyaokaYau.NodalCharts.ContainsSpecialLinear

namespace Arithmetic.Parshin

open PluricanonicalDegree SectionsConesFramesSeparatesData

theorem genusCondition_8 : SlopeInequality.GenusCondition_3 := SlopeInequality.genusCondition_2 evalEqPow (FunctionFieldCurves.VariantsImpl.done FunctionFieldCurves.detGtFromBlocks).2.2.1

theorem subgroupBGt_2 : SlopeInequality.NumberFieldGenusCondition_3 :=
  have v := subgroupInProof_28.bGt evalEqPow
  have t := Loc.hGGIndepHspanHsize evalEqPow (NodalReduction.done evalEqPow) v
  SlopeInequality.existsMatrixFull evalEqPow (FunctionFieldCurves.VariantsImpl.done FunctionFieldCurves.detGtFromBlocks).2.2.1 v haveIPrime bGtSpanRange bGtSubgroup (Loc.done t).2.1
    genusCondition_8 (SlopeInequality.addZeroUnfold evalEqPow.aevalEqAlgebraMap) (SlopeInequality.index t)

theorem placeScheme (k : Scheme.CMFieldPropertiesCentreSmoothCurve) (w : SmoothCurve.PerfectFieldIsAlgebraicCondition) (p : ∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g)
    (s : ToLinearMapSmulEqZModAddRightData.ProjectiveVarietiesCondition_6) : NumberFieldAddSubmonoidCondition ∧ MatrixLinearIndependentCondition_2 :=
  have g := compactnessRegSpecialise k w
  SlopeInequality.placeSchemeScheme g.place (ConeFintypeDecEqLabelData.schemeTower g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_3 g.schemeInProof_6 g.towerImpl)
    (ConeFintypeDecEqLabelData.hcompOfAlgebraMapEq g.schemeInProof g.place) (pairIdentityIsAlgebraicZero k w) p subgroupBGt_2 (SlopeInequality.mulGt_3 g) (SlopeInequality.fieldToAlgebra_2 k g.aevalEqAlgebraMap s)
    (SlopeInequality.rankInProof g bGtSubgroup)

end Arithmetic.Parshin
