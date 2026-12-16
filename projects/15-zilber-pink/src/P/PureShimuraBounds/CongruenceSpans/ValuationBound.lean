import P.PureShimuraBounds.CongruenceSpans.SubringCondition
import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.AutomorphicGradedModel.MatDvdMul
import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura Matrix

theorem subringDvdRfl {F G : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (c2 : PureShimura.F.C2Impl) (ofRealIdentity : SubringCondition_13 F S) (nm : isLeftIsRight F S) (hG : ∀ R, F R ≤ G R) : SubringExistsSingleCondition G S := by
  intro D c M R s l cm k σ h
  have expLeNorm : subringInProof 3 R := ⟨by norm_num, dvd_rfl, le_trans (by norm_num) s.1⟩
  have fix : ∀ a : ℂ, IsAlgebraicSubringCondition (F R) a → σ a = a := fun a ha => h a (withReducibleLeRfl_2 (hG R) (withReducibleLeRfl ha))
  obtain ⟨u, m, kkImpl⟩ := PureShimura.HeckeFrobenius.Lx.existsExpSym_2 l.1 l.2.1 (fix _ (nm D (S.C D) R rfl s M l).ζ) cm.1
    fun i j => fix _ (ofRealIdentity D M R c s l cm k i j)
  refine ⟨fix _ (nm D (S.C D) R rfl s 3 expLeNorm).ζ, ⟨u, m⟩, fun u' m' => PureShimura.AdelicGaloisAction.expSym_2 ?_ kkImpl⟩
  obtain ⟨β, a, b, e⟩ := PureShimura.HeckeFrobenius.Lx.existsSubMembershipY m m'
  simpa [PureShimura.GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.vEqAlgebraicIndependent c2 a cm.1 b.symm] using e M l.1

theorem leRfl_23 {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (c2 : PureShimura.F.C2Impl) (ofRealIdentity : SubringCondition_13 F S) (nm : isLeftIsRight F S) : SubringExistsSingleCondition F S :=
  subringDvdRfl c2 ofRealIdentity nm fun _ => le_rfl

theorem valuationBound_115 {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F) (c2 : PureShimura.F.C2Impl) (ofRealIdentity : SubringCondition_13 F S) (nm : isLeftIsRight F S) : SubringExistsSingleCondition (casesZero F) S :=
  subringDvdRfl c2 ofRealIdentity nm fun R => g.valuationBound 1

end PureShimuraBounds.M
