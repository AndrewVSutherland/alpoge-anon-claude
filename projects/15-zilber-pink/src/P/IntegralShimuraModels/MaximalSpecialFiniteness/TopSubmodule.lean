import P.IntegralShimuraModels.MaximalSpecialFiniteness.MatCommute
import P.PureShimuraVarieties.GaloisActionOnPoints.AnalyticOnNhdMetricCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions.SupportMonomialToHomPermTheory
open Matrix

theorem topSubmodule (bs : SubringBaseCondition) (fpImpl : TorCondition) (al : CharZeroFamCondition) (fkImpl : F.IsCompactRelBoundCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : ValuationPrimesSubmoduleCondition := fun D M M0 M3Impl t x => by
  obtain ⟨U, u, s, sp⟩ := GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.valuationLePow bs fpImpl al fkImpl dimInProof_2 D M M0 M3Impl
  have top := ((dimInProof_2 D ⊤ _).2 t).2.2 U _ u.1 fun y hy => s.ge hy.1
  refine Submodule.span_le.2 ?_ (sp x (top trivial))
  rintro _ ⟨γ, g, rfl⟩
  refine sub_mem (Submodule.subset_span ⟨γ, g, rfl⟩) (Submodule.subset_span ⟨1, one_mem (D.subMembership M), ?_⟩)
  simp [algebraMapIffMul]

end PureShimura.IntegralExpansions.SupportMonomialToHomPermTheory
