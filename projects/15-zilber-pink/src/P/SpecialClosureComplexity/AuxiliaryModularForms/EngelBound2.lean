import P.SpecialClosureComplexity.AuxiliaryModularForms.IsDomain
import P.SpecialClosureComplexity.AuxiliaryModularForms.TermB
import P.SpecialClosureComplexity.AuxiliaryModularForms.Term2
import P.SpecialClosureComplexity.AuxiliaryModularForms.Comp
import P.SpecialClosureComplexity.AuxiliaryModularForms.SupportCoeff
import P.SpecialClosureComplexity.AuxiliaryModularForms.HmonoMultiset
import P.SpecialClosureComplexity.AuxiliaryModularForms.RangeFilterPus
import P.SpecialClosureComplexity.AuxiliaryModularForms.AddSubmonoid
import P.SpecialClosureComplexity.AuxiliaryModularForms.MvPolynomialRingHomCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.IdealMvPolynomial
import P.SpecialClosureComplexity.AuxiliaryModularForms.Derivation
import P.SpecialClosureComplexity.AuxiliaryModularForms.CompContinuousWithinAtContinuousWithinAt
import P.SpecialClosureComplexity.AuxiliaryModularForms.ProveClosedDistanceConstraints2
import P.SpecialClosureComplexity.AuxiliaryModularForms.AevalNeElim
import P.SpecialClosureComplexity.AuxiliaryModularForms.AddIdentityMatrix
import P.SpecialClosureComplexity.AuxiliaryModularForms.MvPolynomialPowerSeries
import P.SpecialClosureComplexity.AuxiliaryModularForms.Count

set_option autoImplicit false
namespace PureShimura.AuxiliaryModularForms.ForAllDataInProof
variable (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (lieCondition_2 : mvPolynomialInProof_2.BaseConditionMinpolyIdentity) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (isSymmEqFromRows : E.LieSubgroupCondition) (mulIdentity_5 : IsAlgebraicSubringCondition_2.CardCondition_4) (S : EvenAevalIdentityValuationData)

theorem isDomainFin : CoeffLogCondition := A.isDomainFin A.isDomainInProof_2 A.fin aevalMvPolynomial_2 (A.isIntegralAdjoin_5 A.evalEqPow A.fin (G.uniformPoints_14 H.hsvImpl))
include aut cn addBound_2 lieCondition_2 addBound_3 dimInProof_3 isSymmEqFromRows mulIdentity_5
theorem cardFiniteDimensional : NumberFieldPolynomialCondition_2 S :=
  have r := isDomainInProof_3 addBound_3
  have b : UniformBoundsSubringCondition S := hchHchart S addBound_3 addIdentityLie
  have memSubtype := lieInProof_28 S
  A.cardFiniteDimensional A.evalEqPow A.isDomainInProof_2 isDomainFin (addSubmonoidInProof_9 isSymmEqFromRows A.evalEqPow) rangeFilterPus (isDomainDom A.evalEqPow pushNotInProof_11) r b lieInProof_18 memSubtype (A.proveClosedDistanceConstraints cn addBound_2 r b)
    (A.isUnitGtElim aut cn addBound_2 r b) (A.mulIdentityNatAbs hmonoMultiset r b lieInProof_18 memSubtype (A.aevalNeElim lieCondition_2 addBound_2 addBound_3 dimInProof_3 r)) mulIdentity_5
theorem engelBound (h : SubgroupCondition_6 S) (mvPolynomialAddBound : AlgEtaleCoordinatesCondition S) (pl : IsAlgebraicSubringCondition_2.MatrixPullCondition) (lp : IsAlgebraicSubringCondition_2.SubringSubalgebraCondition_6 S) : SpecialClosureComplexity.SubmoduleCoprimeCondition S ∧ SpecialClosureComplexity.SubmoduleInsertCondition S :=
  have a := cardFiniteDimensional aut cn addBound_2 lieCondition_2 addBound_3 dimInProof_3 isSymmEqFromRows mulIdentity_5 S
  ⟨h mvPolynomialAddBound a X.addIdentityMatrix lieInProof_18 pl lp IsAlgebraicSubringCondition_2.Q.idealInclusion W.BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin,
    E1Impl.auxCls cn addBound_2 addBound_3 S mvPolynomialAddBound a X.addIdentityMatrix lieInProof_18 pl lp IsAlgebraicSubringCondition_2.Q.idealInclusion W.BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin (SpecialClosureComplexity.BallDifferentiableOnCondition.matrixOfReal cn addBound_2)⟩

end PureShimura.AuxiliaryModularForms.ForAllDataInProof
