import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.UnitToSubring
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.UnitResidue

set_option autoImplicit false
namespace PureShimuraBounds.subalgebraInProof_2
open PureShimura PureShimura.ChevalleyGroups
structure ExplicitInequalitiesImpl (F : ℕ → ℕ) : Prop where
  aevalIdentity : argInProof_2 F MatrixAnalyticOnNhdCondition rfl
  rel : argInProof_2 F MvPolynomialCardCondition rfl
  sc : argInProof_2 F MonotoneCharZeroCondition rfl
  factorialBound : argInProof_2 F NumberFieldFinrankCondition_2 rfl
  aut : argInProof_2 F SubfieldCountableCondition rfl
  rangeFilterEqMul : argInProof_2 F ForAllDataSubringCondition rfl
  matrixEqSubmodule : argInProof_2 F ForAllDataValuationSubringCondition_2 rfl
  lb : argInProof_2 F IsAlgClosedLamCondition rfl
  aevalIff_3 : argInProof_2 F LieSubmonoidCondition rfl
  countableSubmodule : argInProof_2 F Decompositions.ForAllDataValuationSubringCondition_3 rfl
  logLeFinrank : argInProof_2 F BinaryPolynomialTopCondition rfl
  subgroupInProof_55 : argInProof_2 F ForAllDataValuationSubringCondition_4 rfl
  existsIdealSpan : argInProof_2 F SubringAddSubgroupCondition rfl
  fact : argInProof_2 F ToMonoidHomUnderTheory.DifferentiableAnalyticAtCondition rfl
  normLeAdd : argInProof_2 F ToMonoidHomUnderTheory.SubalgebraForAllDataCondition rfl
  reg : argInProof_2 F IsOfFinAddOrderLinearIndependent rfl
  ssImpl : argInProof_2 F SSImpl rfl
  inv : argInProof_2 F IdealValuationSubringCondition rfl
  powDvdIdeal : argInProof_2 F ForAllDataIsLocalRingCondition rfl
  lang : argInProof_2 F ForAllDataIsLocalRingCondition_2 rfl
  nil : argInProof_2 F ForAllDataCharZeroCondition rfl
theorem localResolutionDataNeZero {F : ℕ → ℕ} (g : submoduleCompletion F) : ExplicitInequalitiesImpl F :=
  ⟨aevalIdentity.to g, rel.to g, aevalEqPolynomial_2.to g, factorialBound.to g, subgroupEquiv_2.to g, rangeFilterEqMul.to g, matrixEqSubmodule.to g, toLinearMapToAddMonoidHom.to g, aevalIff_3.to g, countableSubmodule.to g, logLeFinrank.to g, subgroupInProof_55.to g, existsIdealSpan.to g, primrecGtFactorial.to g,
    normLeAdd.to g, idealMemAdjoin.to g, ssImpl.to g, fderivIdentity.to g, powDvdIdeal.to g, valuationLtOne_14.to g, aevalEqZero_2.to g⟩

end PureShimuraBounds.subalgebraInProof_2
