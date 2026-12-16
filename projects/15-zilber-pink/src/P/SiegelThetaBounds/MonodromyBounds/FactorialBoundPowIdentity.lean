import P.SiegelThetaBounds.MonodromyBounds.ProofCondition
import P.MixedShimuraVarieties.CutOutByForms.ConstantFamily
import P.SiegelThetaBounds.MonodromyBounds.AddPosCard

set_option autoImplicit false
namespace MixedShimuraBounds.R
open PureShimura PureShimuraBounds PureShimuraBounds.ValInvImpTheory
theorem factorialBoundPowIdentity (aevalIff_3 : ∀ (S : EvenAevalIdentityValuationData) D, H.ExpSymCharZeroCondition (S.C D)) (forAllDataDetIdentity : PureShimuraBounds.H.ContainsSpecialLinearCondition_13) (idealMembership : ProofCondition_4) {F : ℕ → ℕ} (g : submoduleCompletion F) {S : EvenAevalIdentityValuationData}
    (h : ∀ D R, mvPowerSeries_3 D R → PureShimuraBounds.H.subalgebraInProof S D (F R)) : SubringSubCondition_5 (casesZero F) S := fun D R s a a2 y y' k _ ξ p q => by
  have i := h D R s
  have factorialBoundIdentity := i.totalDegreeEqElim.factorialBound
  have u : F R ≤ A 20 (F R) := powIdentity_2 le_rfl
  obtain ⟨ζ, al, z, e, m, b, smImpl⟩ := forAllDataDetIdentity D _ _ factorialBoundIdentity i.r i.cl i.smImpl
  obtain ⟨c, l, w⟩ := filterInProof_4 (i := 380) (idealMembership S D ζ _ m ⟨i.totalDegreeEqElim.up u, z, ⟨factorialBound factorialBoundIdentity, i.r.trans u, al, PureShimuraBounds.H.impMvPolynomial i.cl u⟩, analyticAtInProof i.matrixIdentity_5, analyticAtInProof i.evalMemMul, e⟩
    (aevalIff_3 S D) (b.trans u) (analyticAtInProof smImpl))
  have := pow_le_pow_right₀ (one_le_two.trans a2) (l.trans (leRflSuccLe g (by decide)))
  exact (w a a2 y y' k ξ p q).imp (H.U.natDegreeScaleRoots · this) (MixedShimura.R.C.prodLeProdPowLePowLeftLe · (fun _ => id) (add_le_add le_rfl this))
end MixedShimuraBounds.R
