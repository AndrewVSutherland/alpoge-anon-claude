import P.PureShimuraBounds.ModelsAndOptimalHeights.SubfieldElim
import P.PureShimuraBounds.ModelsAndOptimalHeights.SymFin

theorem TopTheory.rootInProof_6 : DedekindZetaIsArithFrobAtTheory.KeepCondition → PureShimuraBounds.AnyModelBoundsWithEqns := fun h =>
  UseIterateAddApplyTheory.subfieldElim h fun F ok al => PureShimuraBounds.RelIndexSepTheory.ForAllDataInProof.rootInProof_6 (PureShimuraBounds.J.toLexIdentity h) F ok al (UseIterateAddApplyTheory.subgroupIffMatrix h)
