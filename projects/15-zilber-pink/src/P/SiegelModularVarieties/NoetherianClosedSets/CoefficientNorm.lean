import P.MumfordTateHeights.SymplecticBlockEmbeddings.SubIsSymm
import P.MixedShimuraVarieties.MixedShimuraData.ConjOfAssociativeAlgebra
import P.MumfordTateHeights.ThetaFunctions.StatementEqProofType
set_option autoImplicit false

namespace OptimalSubvarieties.G
open SiegelModularVarieties
theorem coefficientNormSubmoduleFrame_5 (G : DomIntegralIdentityFinFaceData) : ProbabilityMeasureMeasureCondition := castGtNeSec G.f.coefficientNormInProof_4 G.f.coeffX
theorem coefficientNormSubmoduleFrame_4 (G : DomIntegralIdentityFinFaceData) (F : submoduleFrame) (h : IdealMvPolynomialCondition_3) (b : B1Impl) : CoeffMembershipSingleCondition := ackBoundLift G.f.coefficientNormInProof_4 F.extInProof_8 h b
theorem coefficientNormSubmoduleFrame_2 (G : DomIntegralIdentityFinFaceData) (F : submoduleFrame) (b : B1Impl) : CoreConditionTCondition := tSrc G.f.coefficientNormInProof_4 G.f.coeffX F.extInProof_10 F.extInProof_8 F.lieCondition b
theorem tUCondition_3 (G : DomIntegralIdentityFinFaceData) (F : submoduleFrame) (h : IdealMvPolynomialCondition_3) (b : B1Impl) : TUCondition := tUCondition G.f.coefficientNormInProof_4 G.f.coeffX F.extInProof_10 F.extInProof_8 h b
theorem coefficientNormSubIff (G : DomIntegralIdentityFinFaceData) (F : submoduleFrame) (h : IdealMvPolynomialCondition_3) (b : B1Impl) : SubIsSymmCondition :=
  subIsSymm_2 G.f.coefficientNormInProof_4 G.f.coeffX G.f.conjInProof_18 G.f.conjInProof_53 G.f.coeffX_6 G.generalTypeLeAdjoin
    (MumfordTateBounds.T.impLieMem G.f.coefficientNormInProof_4 G.f.conjInProof_48 G.f.conjInProof_18 G.f.coeffX_14 G.f.coeffX_10 G.f.conjInProof_53 G.f.coeffX_8) G.conj F.extInProof_7 F.extInProof_10 F.extInProof_8 F.extInProof_9 F.extInProof_3 F.extInProof_20 F.extInProof_23
    h b (coefficientNormSubmoduleFrame_4 G F h b) (tUCondition_3 G F h b) (coefficientNormSubmoduleFrame_2 G F b)
theorem coefficientNormInProof_33 (G : DomIntegralIdentityFinFaceData) (F : submoduleFrame) (h : IdealMvPolynomialCondition_3) (b : B1Impl) : MvPolynomialCondition := submoduleCompletionEval G.f.coefficientNormInProof_4 b (coefficientNormSubmoduleFrame_4 G F h b)
end OptimalSubvarieties.G
