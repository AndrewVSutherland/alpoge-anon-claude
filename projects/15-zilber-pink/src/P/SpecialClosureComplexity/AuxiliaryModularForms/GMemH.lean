import P.SpecialClosureComplexity.AuxiliaryModularForms.KTor
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition

set_option autoImplicit false
namespace PureShimura.E7.submoduleZMod_5
open PureShimura.AdelicGaloisAction PureShimura.SpecialClosureComplexity

theorem gMemH (lv : F.CanonicalHeightsImpl) (c2 : F.C2Impl) (m0 : modelInProof_2) (univPiFinset : ArithmeticActionSpanBoundCondition) : SubalgebraExpSymCondition := by
  intro D C k y M h p
  obtain ⟨k₂, f, e⟩ := R.idealMembership_2 lv c2 m0 univPiFinset h (M := 3 * M) (by omega) ⟨M, rfl⟩
  haveI := h.2.1
  have a : k ≤ k ⊔ k₂ := le_sup_left
  have b : k₂ ≤ k ⊔ k₂ := le_sup_right
  refine ⟨k ⊔ k₂, a, ⟨h.1, inferInstance, a h.2.2.1, fun i j => a (h.2.2.2 i j)⟩, ?_⟩
  rintro u ⟨σ, s, m⟩
  exact expSym_2 ((C.wf _ _ _ _ m).2.2.2.1 M (3 * M) (by omega) ⟨3, mul_comm _ _⟩)
    (expSym_4 ⟨3, mul_comm _ _⟩ (e σ (R.matrixIff_2.2 fun x hx => s x (b hx)) u m))

end PureShimura.E7.submoduleZMod_5
