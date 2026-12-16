import P.MilnorWoodMethod.HolomorphicFormNorms.GermMeromorphicAt
import P.MilnorWoodMethod.HolomorphicFormNorms.RankLeMinpoly
import P.MilnorWoodMethod.HolomorphicFormNorms.LenAnalyticAt
import P.MilnorWoodMethod.HolomorphicFormNorms.EquivOfMinpoly
import P.MilnorWoodMethod.HolomorphicFormNorms.FiniteTypeIffQuotientMvPolynomial
import P.MilnorWoodMethod.HolomorphicFormNorms.MapSmul
import P.MilnorWoodMethod.HolomorphicFormNorms.MapMul
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsRootIff
import P.MilnorWoodMethod.HolomorphicFormNorms.IsAdmissibleCells
import P.MilnorWoodMethod.HolomorphicFormNorms.CellFormHeight
import P.MilnorWoodMethod.HolomorphicFormNorms.CellHform
import P.MilnorWoodMethod.HolomorphicFormNorms.CellHform4
import P.MilnorWoodMethod.HolomorphicFormNorms.CellHform3
import P.MilnorWoodMethod.HolomorphicFormNorms.CellLen

namespace Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3

theorem filterInProof_2 : BirationalData where
  cellsInProof_15 := cellsRootIff_3
  cellsInProof_12 := isAdmissibleCells
  cellsInProof_16 := cellFormHeight
  cellsInProof_18 := cellHform_2
  cellsInProof_26 := cellHform_4
  cellsInProof_20 := cellHform_3
  genusRootArithmetic := cellLen

theorem genusRootArithmetic (orderInProof : TopologicalSpaceMeromorphicAt) (cells : GenusImpl.NormalForms.TopIntSmulSubData) (freeRingFilterCondition : MetricDistPData) (tableInProof_2 : IsUnitSmallCondition_2)
    (nestedInProof : RootMonodromy.MonicNatDegreeCondition) (filterInProof_8 : RootMonodromy.AnalyticAtSeparableCondition) : CellFiniteTypeCondition := by
  have cellsInProof := GenusImpl.MetricBallCondition.hCompOver
  have arithmeticCondition_7 := GenusImpl.MetricBallCondition.rootArithmetic_2
  have cellsInProof_2 := GenusImpl.MetricBallCondition.lenAnalyticAt arithmeticCondition_7
  have cellsInProof_14 := GenusImpl.MetricBallCondition.equivOfMinpolyInProof nestedInProof filterInProof_8 arithmeticCondition_7
  have cellsInProof_5 := GenusImpl.MetricBallCondition.finiteTypeIffQuotientMvPolynomial
  have cellsInProof_4 := GenusImpl.MetricBallCondition.cellsRootIff cells
  have cellsInProof_6 := GenusImpl.MetricBallCondition.cellsFilter cells cellsInProof_14
  exact filterInProof_2.top ⟨orderInProof, cells, freeRingFilterCondition, tableInProof_2, cellsInProof, arithmeticCondition_7, cellsInProof_2, cellsInProof_5,
    cellsInProof_4, cellsInProof_6⟩

end Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3
