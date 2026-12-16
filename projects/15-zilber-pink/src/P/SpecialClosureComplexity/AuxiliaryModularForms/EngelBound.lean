import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.ExistsSubmodule4
import P.SpecialClosureComplexity.AuxiliaryModularForms.ExistsSubmodule3
import P.SpecialClosureComplexity.AuxiliaryModularForms.ExistsSubmodule
import P.SpecialClosureComplexity.AuxiliaryModularForms.ExistsSubmodule2
import P.SpecialClosureComplexity.AuxiliaryModularForms.EngelBound2

set_option autoImplicit false
namespace PureShimuraBounds.NumberFieldFullCondition.C
open PureShimura ValInvImpTheory AuxiliaryModularForms
theorem cardFiniteDimensional (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (kroneckerMapEqTrace : InvariantKernel.ModelClosedConditionCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (lieCondition_2 : mvPolynomialInProof_2.BaseConditionMinpolyIdentity) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (S : EvenAevalIdentityValuationData) : NumberFieldFullCondition.NumberFieldPolynomialCondition_2 S :=
    fun n R factorialBoundIdentity hn ⟨_, a₀, nu⟩ ⟨_, a₁, ch⟩ ⟨_, a₂, ta⟩ => by
  have r := isDomainInProof_3 addBound_3
  have b : UniformBoundsSubringCondition S := hchHchart S addBound_3 addIdentityLie
  obtain ⟨_, p, mulIdentity_5⟩ := IsAlgebraicSubringCondition_2.Q.existsSubmodule_31 factorialBoundIdentity cn kroneckerMapEqTrace addBound_2 a₀ a₁ a₂ nu ch ta
  obtain ⟨_, q, cl⟩ := AuxiliaryModularForms.A.existsSubmodule_18 factorialBoundIdentity cn addBound_2 r b hn
  have t : 2 * n ≤ A 1 R := evalGtIdentity factorialBoundIdentity (coeffEqSupport factorialBoundIdentity (by decide)) hn
  exact filterInProof_4 (AuxiliaryModularForms.A.existsSubmodule_27 (factorialBound (j := 12) factorialBoundIdentity) AuxiliaryModularForms.A.isDomainInProof_2 (addSubmonoidInProof_9 E.FundamentalDomainIntegerLatticeTheory.isSymmEqFromRows AuxiliaryModularForms.A.evalEqPow) rangeFilterPus (isDomainDom AuxiliaryModularForms.A.evalEqPow pushNotInProof_11) r b
    lieInProof_18 (lieInProof_28 S) (AuxiliaryModularForms.A.isUnitGtElim aut cn addBound_2 r b) (C₂ := 2 * n + 8) (powIdentity_2 hn) (up (ad factorialBoundIdentity t (coeffEqSupport factorialBoundIdentity (by decide)))) (up q) (up t) p
    (fun e => AuxiliaryModularForms.A.finPowBound AuxiliaryModularForms.A.fin (AuxiliaryModularForms.A.isIntegralAdjoin_5 AuxiliaryModularForms.A.evalEqPow AuxiliaryModularForms.A.fin (G.uniformPoints_14 H.hsvImpl)) (aevalMvPolynomial_10 e)) (fun _ _ => by omega) cl
    (AuxiliaryModularForms.A.tanFinrankIdentity hmonoMultiset r b lieInProof_18 (lieInProof_28 S) (AuxiliaryModularForms.A.aevalNeElim lieCondition_2 addBound_2 addBound_3 dimInProof_3 r) n) mulIdentity_5)
theorem engelBound (pf : IsAlgebraicSubringCondition_2.submoduleSubmodule_2) (addBoundMinpolyIdentity : IsAlgebraicSubringCondition_2.submoduleDep_5) (continuousGtOfReal : IsAlgebraicSubringCondition_2.MvPolynomialSubmoduleCondition_3) (detNeDiagonal : IsAlgebraicSubringCondition_2.ValuationSubringIsHomogeneous_2) (matrixEqExp : IsAlgebraicSubringCondition_2.PtsCardCarrierCondition) (pl : IsAlgebraicSubringCondition_2.MatrixPullCondition) (S : EvenAevalIdentityValuationData) : NumberFieldFullCondition.SubmoduleCoprimeCondition S :=
    fun D n R cr factorialBoundIdentity hn ⟨_, a₁, mvPolynomialAddBound⟩ ⟨_, a₂, axImpl⟩ ⟨_, a₃, hk⟩ =>
  have t : ∀ {j}, 2 ≤ A j R := coeffEqSupport factorialBoundIdentity (by decide)
  filterInProof_4 (IsAlgebraicSubringCondition_2.Q.existsSubmodule_14 (factorialBound (j := 4) factorialBoundIdentity) S X.addIdentityMatrix lieInProof_18 pl IsAlgebraicSubringCondition_2.Q.idealInclusion W.BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin cr (powIdentity_2 hn) (powIdentity_2 a₁) (powIdentity_2 a₂)
    (ad factorialBoundIdentity (ad factorialBoundIdentity (evalGtIdentity factorialBoundIdentity t (finrankEqSubmodule factorialBoundIdentity (powIdentity_2 hn) t)) (evalGtIdentity factorialBoundIdentity t (powIdentity_2 a₃))) (coeffEqSupport factorialBoundIdentity (by decide))) mvPolynomialAddBound axImpl
    (IsAlgebraicSubringCondition_2.Q.algInProof_7 S pf addBoundMinpolyIdentity continuousGtOfReal detNeDiagonal IsAlgebraicSubringCondition_2.Q.idealInclusion matrixEqExp hk))
end PureShimuraBounds.NumberFieldFullCondition.C
