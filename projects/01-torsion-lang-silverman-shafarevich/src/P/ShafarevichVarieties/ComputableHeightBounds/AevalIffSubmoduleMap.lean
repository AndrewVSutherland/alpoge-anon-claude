import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.AlternantForms.ProdProdTypeProdUnivSucc
set_option autoImplicit false

namespace ProjectiveVarieties.E

theorem aevalIffSubmoduleMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → TendstoFinsetSumCondition := fun _ _ _ _ _ _ _ _ hd h =>
  ⟨H3Impl.aevalIff hd (H3Impl.le h), fun β => H3Impl.zModIff hd h β fun z => Submodule.subset_span ⟨z, rfl⟩⟩

end ProjectiveVarieties.E
