import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubmoduleSubalgebraValuationBound
import P.PureShimuraBounds.EffectiveWitnesses.SMemEval
import P.PureShimuraBounds.EffectiveWitnesses.AckFrameCondition

set_option autoImplicit false
namespace PureShimuraBounds.NumberFieldFullCondition
open PureShimura J
theorem derivationConditionFrame {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (ty : SpecialClosureComplexity.AevalIdentitySubmoduleSubmodule) (el : SpecialClosureComplexity.topInProof_5) (derivationCondition_2 : E.DerivationCondition) (dimInProof_2 : PureShimura.F.LieValuationPrimesCondition) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (ul : SpecialClosureComplexity.MemPtsSubMembershipCondition_2)
    (isHomogeneousIdentity : SpecialClosureComplexity.SubmoduleCompletionBaseCondition) (fr : RangeGenCondition) (g : submoduleCompletion F) (frameInProof_7 : J.NormedAddCommGroupNormedSpace_8 F) (totalDegreeEqElim : MvPolynomialSubgroupCondition_6 F) (ws : X.submoduleInProof_61 F S) : TotalDegreeEvalCondition_2 (casesZero (casesZero F)) := fun D D' R c c' => by
  obtain ⟨n, l, h⟩ := sMemEval ty el derivationCondition_2 dimInProof_2 auImpl cn ul isHomogeneousIdentity fr g frameInProof_7 c.toLexIdentity (totalDegreeEqElim D R _ (ofRealIdentity c) le_rfl).1 (totalDegreeEqElim D' R _ (ofRealIdentity c') le_rfl).1
    fun n R' a b d => (ws D n R' (c.mono ((idLeG g R).trans a)) b d).polynomialMvPolynomial
  exact ⟨n, l.trans ((depInProof_8 g R 2 99).trans (sBound_6 (submoduleCompletion_2 g) R)), fun j R' a b => (h j _ (g.mono a) (b.trans (idLeG g R'))).up
    (((submoduleCompletion_2 g).mono (sBound_6 g R')).trans (depInProof_8 (submoduleCompletion_2 g) R' 2 99))⟩
end PureShimuraBounds.NumberFieldFullCondition
