import P.PureShimuraVarieties.AdelicGaloisAction.Subalgebra
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open IntermediateField

theorem algebIdentity (cjImpl : LieValuationPrimesCondition_2) (lieClosure : F.LieClosureCondition) (S : EvenAevalIdentityValuationData) : SubMembershipValuationCondition := subalgebraInProof_159 fun D C x hx i j => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : EvenAevalIdentityValuationData, S.C D = C := ⟨⟨Function.update S.C D C⟩, Function.update_self D C S.C⟩
  have := adjoin.finiteDimensional ((S.C D).base 3 three_pos dvd_rfl).2.isIntegral
  refine isIntegral_trans (A := ℚ⟮(S.C D).ζ 3⟯) _ (IsAlgebraic.isIntegral ((SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof ℚ⟮(S.C D).ζ 3⟯.toSubfield
    (Module.finBasis ℚ ℚ⟮(S.C D).ζ 3⟯).equivFun.injective.countable).2.1 _
    (((lieClosure D).1.image fun y => (S.C D).θ 3 y i / (S.C D).θ 3 y j).mono ?_)))
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := (S.C D).ex 3 σ three_pos dvd_rfl (f _ (mem_adjoin_simple_self ℚ _))
  obtain ⟨x', u, m, c⟩ := a x hx.1
  exact ⟨x', ((lieClosure D).2.1 x' (b _ _ _ m c).2.1).2 ((cjImpl S D σ x x' u m).1.trans (((lieClosure D).2.1 x hx.1).1 hx)),
    (smulApplySmulEqMulEq_3 (b _ _ _ m c).2.2 i j).trans (map_div₀ σ _ _).symm⟩

end PureShimura.SpecialPointFrobenius
