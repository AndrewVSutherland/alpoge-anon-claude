import P.MixedShimuraVarieties.MixedCaseAssembly.IndexMatrixCondition
import P.PureShimuraVarieties.ChebotarevInputs.EvalMemMul

theorem MixedShimura.RelationTransGenCondition.univPiFinset : DedekindZetaIsArithFrobAtTheory_2.KeepCondition → MixedShimura.ZilberPink := fun h => MixedShimura.RelationTransGenCondition.rootElim (PureShimuraProof.evalMemMul h)
