import P.PureShimuraVarieties.ProjectiveEmbeddings.Finiteness
import P.SiegelModularVarieties.PureShimuraAssembly.LieBoth

set_option autoImplicit false
namespace PureShimuraFromComplexityBound

theorem powLeDist_2 : PureShimura.ProjectiveEmbedding.padicAlgCl :=
  have o : AllData := ⟨⟩
  ⟨submoduleMatrix_29 o, submoduleMatrix_34 o, submoduleMatrixHselfUnfold_2 o, submoduleMatrixHselfUnfold o, subgroupInProof_33 o, binaryPolynomial_2 o, subIff_13 o, subgroupBinaryPolynomial o, submoduleMatrixBinaryPolynomial_2 o,
    submoduleMatrixCoefficientNorm_3 o, allDataHcomapRange o, powerSeriesCoefficientNorm o, canonicalHeights_7 o, lieLieTheor o, lieLieTheor_2 o, lieCanonicalHeights_2 o, lieHcMin_2 o, lieHcMin o,
    lieHcMin_3 o, canonicalHeightsSubgroupZMod_2 o, lieTheor o, subringSubgroupZMod o, submoduleMatrixCanonicalHeights o, mvPolynomialCanonicalHeights o, lieTheorSubring o, findLie o, subgroupZModSubgroup_2 o,
    mvPolynomialInProof_79 o, mvPolynomialInProof_48 o, mvPolynomialInProof_68 o, mvPolynomialInProof_58 o, mvPolynomialInProof_69 o, mvPolynomialInProof_136 o, mvPolynomialInProof_75 o, subgroupZMod_27 o,
    subgroupZModMatrixCondition o, subgroupZMod_14 o⟩
theorem ofRealIdentity (h : ∀ S, PureShimura.ContainsSpecialLinearCondition S) : ∃ S, PureShimura.ToRCondition S := Nonempty.elim (subgroupSubalgebraSubring ⟨⟩) fun S =>
  ⟨S, subgroupZModSubIff ⟨⟩ S (h S) (spanBound_14 ⟨⟩ S (h S)) (subgroupZModFindLie ⟨⟩ S)⟩

theorem coeffEqConstantCoeff (h : ∀ S, PureShimura.ContainsSpecialLinearCondition S) : PureShimura.RothCondition := PureShimura.ProjectiveEmbedding.addSubmonoidInProof_3 powLeDist_2 (mvPolynomialInProof_66 ⟨⟩) (linearIndependentIff h) (ofRealIdentity h)
theorem coeffIdentity_3 (h : ∀ S, PureShimura.ContainsSpecialLinearCondition S) : PureShimura.MatrixHcritCondition := PureShimura.ProjectiveEmbedding.finiteness powLeDist_2 (mvPolynomialInProof_66 ⟨⟩) (linearIndependentIff h) (ofRealIdentity h)

end PureShimuraFromComplexityBound
