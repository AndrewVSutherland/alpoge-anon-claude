import P.MixedShimuraVarieties.DatumProducts.AutMod
import P.MixedShimuraVarieties.MixedCaseAssembly.IndexMatrixCondition
import P.MixedShimuraVarieties.AlgebraicSpecialization.IdealMembership
import P.MixedShimuraVarieties.AlgebraicSpecialization.ProdImage
import P.MixedShimuraVarieties.AlgebraicSpecialization.CutExistsInjective
import P.MixedShimuraVarieties.AlgebraicSpecialization.Good

set_option autoImplicit false
namespace ModSpecTheory.RelationTransGenCondition
open PureShimura MixedShimura MixedShimura.RelationTransGenCondition
theorem submoduleInProof_41 : Xb :=
  ⟨submoduleFrameSubalgebra, lieCanonicalHeights, spanIdentityUniformPoints, MixedSiegelCaseAssembly.submoduleMatrixCoefficientNorm_2 ⟨⟩, MixedSiegelCaseAssembly.allDataSubmoduleMatrix ⟨⟩, MixedSiegelCaseAssembly.submoduleMatrixIdealCondition_3 ⟨⟩, SymplecticEmbeddingZilberPink.ToCConjOfRealTheory.vEqZero MidExtTheory.pts MidExtTheory.gEqInl, o.en, A.finValuation lieCanonicalHeights, ModelSequenceOfBlowupsCondition.subringInProof_19 submoduleFrameSubalgebra,
    A.finValuationAtlas submoduleFrameSubalgebra lieCanonicalHeights, coreCondition_8 ⟨⟩, coreCondition_9 ⟨⟩, coreCondition_7 ⟨⟩, coreCondition_11 ⟨⟩, coreConditionTheore ⟨⟩, coreConditionAtlas ⟨⟩, coreConditionPts_2 ⟨⟩, expIdentityCoreCondition ⟨⟩, coreCondition_21 ⟨⟩, coreCondition_41 ⟨⟩, conjCoreCondition ⟨⟩,
    coreConditionStarIdentity ⟨⟩, coreCondition_13 ⟨⟩, starIdentityCoreCondition ⟨⟩, coreCondition_37 ⟨⟩, ambientCoreCondition ⟨⟩, coreConditionAmbient ⟨⟩, coreConditionAmbient_2 ⟨⟩, normBoundCoreCondition ⟨⟩, subgroupEquivUniformBounds ⟨⟩, matrixProjectiveVarieties ⟨⟩, denCoreCondition ⟨⟩, coreCondition_20 ⟨⟩,
    coreCondition_22 ⟨⟩, subMembershipCoreCondition ⟨⟩⟩
theorem rangeIdentity_2 {k : ℕ} (hk : 6 ≤ k) : subgroupRingAut k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have f := MixedSiegelBounds.J.algebraMapMapRingHom (n := n) (by omega)
  exact ModSpecTheory.rangeIdentity_2 submoduleInProof_41 ⟨f.good, f.valueEqZero_17, f.pair, f.as⟩ (insertLeSpan OptimalSubvarieties.UniformizingMaps.mvPolynomialIffEval (MixedSiegelCaseAssembly.extInProof_68 ⟨⟩) f.good)
theorem xEqZero {k : ℕ} (hk : 7 ≤ k) : modularFormInProof k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact ModSpecTheory.xEqZero submoduleInProof_41 (rangeIdentity_2 (by omega)) (rangeIdentity_2 (by omega))
theorem maxFactorial {k : ℕ} (hk : 8 ≤ k) (S : EvenAevalIdentityValuationData) (e : ContainsSpecialLinearCondition S) : SubfieldFiniteDimensionalCondition k S ∧ subalgebraInProof_13 k S :=
  ModSpecTheory.maxFactorial submoduleInProof_41 hk (rangeIdentity_2 (by omega)) (MixedSiegelBounds.J.idealMembership MixedSiegelBounds.J.prodImage MixedSiegelBounds.J.cutExistsInjective) (MixedSiegelBounds.J.hb MixedSiegelBounds.J.cutExistsInjective)
    (fun _ _ l => MixedSiegelBounds.L.pureLowLeAddRight (MixedSiegelCaseAssembly.submoduleExt_2 ⟨⟩) (MixedSiegelCaseAssembly.submoduleInProof_304 ⟨⟩) MixedSiegelBounds.J.coefficientNormSubgroupRel (l.mono (by omega) le_rfl)) S
    (hcomapRangeAevalIffMap ⟨⟩ S e) (plusSubMembership ⟨⟩ S) (redPowBoundMap ⟨⟩ S e) (o.ofRealIdentity S e)
end ModSpecTheory.RelationTransGenCondition
