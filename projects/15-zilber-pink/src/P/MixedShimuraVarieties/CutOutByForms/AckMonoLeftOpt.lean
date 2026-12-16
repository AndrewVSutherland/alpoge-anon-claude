import P.PureShimuraBounds.CanonicalModels.MidElim
import P.MixedShimuraVarieties.CutOutByForms.Subgroup
import P.MixedShimuraVarieties.CutOutByForms.SepPowerset
import P.PureShimuraBounds.ZariskiClosureBounds.InrInjectiveForallMemRange
import P.MixedShimuraVarieties.MixedShimuraBounds.ExpIdentity
import P.MixedShimuraVarieties.CutOutByForms.AutC
import P.MixedShimuraVarieties.ThetaFormComparison.FrameMatrixCondition
import P.MixedShimuraVarieties.CutOutByForms.StarIdentityLie
import P.MixedShimuraVarieties.ThetaFormComparison.Module2

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura MixedShimura.RelationTransGenCondition MixedShimuraBounds.Q
open PureShimuraBounds.K.ForAllDataInProof MixedSiegelBounds.J
theorem frameInProof_93 : frameInProof 6 (1 + 2) ContainsSpecialLinearSubCondition_8 := mulEqDiagonal (X := SubmoduleCardCondition_8) (fun F g em n D μ₀ h R N b s inlInr_2 l => by
  obtain ⟨γ, r, B, 𝔲, e, s1⟩ := em n D μ₀ h R b s
  obtain ⟨e', s2, k⟩ := InvInvZpowNegOneTheory.valuationBound_44 submoduleFrameSubalgebra lieCanonicalHeights denIsIntegral subgroupRelFderivIdentity_2.good F g n D μ₀ h γ r B 𝔲 e _ N s1 inlInr_2 (l.trans (rStrictBound g R).le)
  have u : F (F R) ≤ PureShimuraBounds.casesZero F R := powBoundInProof_28 (m := 2) (n := 99) g (by norm_num) R
  exact ⟨γ, r, B, 𝔲, e', LeOfAddRightLeOfNatLeTheory.starIdentity_2 s2 u, fun M Λ a c => k M Λ a ((Nat.factorial_dvd_factorial u).trans c)⟩) supIdentity
theorem posExistsNatOneDivLt {S : EvenAevalIdentityValuationData} (x : FrameExplicitInequalitiesFacData S) : Heights := by
  have hx := elimBound_2 (SubsetInterMaximalTheory.expIdentity_32 submoduleFrameSubalgebra intermediateFieldInProof_11 colLeSpan denIsIntegral detIdentity_2 aevalIdentityElim) (up (pxImpl x) 19 930) (subgroupInProof_61 x).1
  have rtImpl := mulEqDiagonal (X := (MvPolynomialCarrier_2 · S)) (Y := (MvPolynomialAnalyticOnNhdCondition · S)) (fun F g p => SubmoduleMatrixCondition.totalDegreeEqAeval submoduleFrameSubalgebra lieCanonicalHeights (subgroupEquivUniformBounds ⟨⟩) idealEqLog (PureShimuraFromComplexityBound.subringInProof_70 ⟨⟩) computableGt
    (commuteInProof.sSupInsert PureShimuraBounds.B.TopHidingTheory.natDegreeNeEval) F S g p.nm) (pxImpl x)
  have sz : frameInProof 6 1 SubmoduleSpanCondition_15 := fun _ g _ => ZeroOfEvalZeroRootsMapTheory.starIdentityLie submoduleFrameSubalgebra (coreCondition_7 ⟨⟩) (normBoundCoreCondition ⟨⟩) denIsIntegral PureShimuraBounds.B.TopHidingTheory.natDegreeNeEval PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition.mulBoundCastBound g
  have g := PureShimuraBounds.J.submoduleCompletion_7 (m := 19) (by decide)
  obtain ⟨p, q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ := analyticAtGtPolynomial (up (pxImpl x) 19 940) (analyticAtGtPolynomial (up frameInProof_93 19 940) (analyticAtGtPolynomial (up mulMembership 19 940) (analyticAtGtPolynomial (up (subgroupInProof_61 x).2 19 940)
    (analyticAtGtPolynomial (up hx 19 940) (analyticAtGtPolynomial (up rtImpl 19 940) (up sz 19 940)))))) _ g le_rfl
  exact inlInrSubMembership SiegelOptimalBounds.rangeIdentity_2 (matrixProjectiveVarieties ⟨⟩) (coreCondition_7 ⟨⟩) (normBoundCoreCondition ⟨⟩) LcoeffApplyLcoeffTheory.zeroLocusGt (SboSUnionTheory.opt submoduleFrameSubalgebra (coreCondition_8 ⟨⟩) lieCanonicalHeights.base
    (coreCondition_7 ⟨⟩) (normBoundCoreCondition_2 ⟨⟩) (normBoundCoreCondition ⟨⟩) (uniformBoundsMatrix ⟨⟩) (subgroupEquivUniformBounds ⟨⟩) (matrixProjectiveVarieties ⟨⟩) (projectiveVarietiesMulMembership ⟨⟩) (valFderivDen ⟨⟩) (coreConditionSubring ⟨⟩) (subringCoreCondition ⟨⟩) (coreCondition_17 ⟨⟩) (coreCondition_14 ⟨⟩) (coreConditionPts ⟨⟩)) aevalIdentityElim pderivIdentity_3 p.grImpl.tosubmoduleCompletion
    (fun R r => (PureShimuraBounds.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm q1Impl q2Impl q3Impl q4Impl q5 q6
theorem rootInProof (h : DedekindZetaIsArithFrobAtTheory.KeepCondition) : Heights := (PureShimuraBounds.existsExplicitInequalitiesSubfield (PureShimuraBoundsProof.subfieldInProof_47 ⟨h⟩)).elim fun S n => posExistsNatOneDivLt (frameGt_16 ⟨h⟩ S n)
end MixedShimuraBounds.J
