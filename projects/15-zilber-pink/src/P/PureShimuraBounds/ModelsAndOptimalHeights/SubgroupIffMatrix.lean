import P.PureShimuraBounds.ComplexityPropagation.MaxLeIoi
import P.PureShimuraBounds.ModelsAndOptimalHeights.UpForallMemRange2
import P.PureShimuraBounds.AlgebraicPointConditions.CoeffCondition
import P.PureShimuraBounds.AlgebraicPointConditions.MaxIdentity

set_option autoImplicit false
namespace UseIterateAddApplyTheory
open PureShimuraBounds PureShimuraBounds.J PureShimuraProof
theorem rootInProof (h : DedekindZetaIsArithFrobAtTheory.KeepCondition) : HyperbolicUniformPointsCondition :=
  have o := toLexIdentity h
  Q.H.rootInProof (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_69 o) (evalEqOne o) (submoduleMatrix_29 o) (maxLeIoi h)
theorem subgroupIffMatrix (h : DedekindZetaIsArithFrobAtTheory.KeepCondition) : CoeffCondition :=
  have o := toLexIdentity h
  evalIff h fun F k => SubgroupEqDivIffTheory.coeffCondition_38 o (SubgroupEqDivIffTheory.EvalSubmoduleCondition.maxIdentity (canonicalHeights_7 o) (mvPolynomialInProof_69 o) (mvPolynomialInProof_58 o) (evalEqOne o) (SubgroupEqDivIffTheory.finrankEqProd o)) F (k 0 (by decide)).1.grImpl.1
    (i3Impl F ▸ (k 3 (by decide)).2.1) (i4Impl F ▸ (k 4 (by decide)).2.1) (i4Impl F ▸ (k 4 (by decide)).1)
end UseIterateAddApplyTheory
