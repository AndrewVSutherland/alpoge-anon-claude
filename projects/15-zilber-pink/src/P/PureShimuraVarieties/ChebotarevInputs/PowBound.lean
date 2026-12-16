import P.PureShimuraVarieties.ChebotarevInputs.CoeffIdentity
import P.PureShimuraVarieties.ChebotarevInputs.FoundationsLemmas2
import P.PureShimuraVarieties.ChebotarevInputs.EvalMemMul

theorem PureShimuraProof.powBoundInProof_10 : DedekindZetaIsArithFrobAtTheory_2.KeepCondition → PureShimura.RothCondition ∧ PureShimura.MatrixHcritCondition := fun h =>
  ⟨PureShimuraFromComplexityBound.coeffEqConstantCoeff (PureShimuraProof.elimInProof_109 h), PureShimuraFromComplexityBound.coeffIdentity_3 (PureShimuraProof.elimInProof_109 h)⟩
