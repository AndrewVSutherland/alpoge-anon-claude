import P.MilnorWoodMethod.HolomorphicFormNorms.GermMeromorphicAt
import P.MilnorWoodMethod.HolomorphicFormNorms.RankLeMinpoly
import P.MilnorWoodMethod.HolomorphicFormNorms.LenAnalyticAt
import P.MilnorWoodMethod.HolomorphicFormNorms.EquivOfMinpoly
import P.MilnorWoodMethod.HolomorphicFormNorms.FiniteTypeIffQuotientMvPolynomial
import P.MilnorWoodMethod.HolomorphicFormNorms.MapSmul
import P.MilnorWoodMethod.HolomorphicFormNorms.AlgebraMapChart
import P.MilnorWoodMethod.HolomorphicFormNorms.MapMul
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsCell2
import P.MilnorWoodMethod.HolomorphicFormNorms.CellHform2
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsCell3
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsCell
import P.MilnorWoodMethod.HolomorphicFormNorms.MapMul2

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

theorem filterInProof_2 : BirationalData where
  cellsInProof := hCompOver
  arithmeticCondition_7 := rootArithmetic_2
  cellsInProof_2 := lenAnalyticAt
  cellsInProof_14 := equivOfMinpolyInProof
  cellsInProof_5 := finiteTypeIffQuotientMvPolynomial
  cellsInProof_4 := cellsRootIff
  cellsInProof_3 := algebraMapChart
  cellsInProof_6 := cellsFilter
  formsImpl := cellsCell_4
  size := cellHform
  cellsInProof_25 := cellsCell
  cellsInProof_22 := cellsCell_2
  genusRootArithmetic := cellLen

theorem genusRootArithmetic (iooNeHasDerivAt : TopologicalSpaceMeromorphicAt) (cells : NormalForms.TopIntSmulSubData) (roots : RootMonodromy.MonicNatDegreeCondition) (filterInProof_8 : RootMonodromy.AnalyticAtSeparableCondition) :
    CellFiniteTypeCondition := filterCells iooNeHasDerivAt cells roots filterInProof_8 filterInProof_2

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
