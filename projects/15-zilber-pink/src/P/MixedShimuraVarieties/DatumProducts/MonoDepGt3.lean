import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.RedL

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Matrix Metric MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData MvPolynomialMetricCondition)
open OptimalSubvarieties (detNeAlgebraMap baseVarInProof mvPolynomialIdentity_2)
open OptimalSubvarieties.N (wSubsetX_2 ackMembershipMembership invNeZeroSmulSmul mvPolynomialIdentity_25)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {κ κ' S : Type} (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (h3 : 3 ∣ M)
include a x₀ traceMemSpan l1 h3
omit traceMemSpan l1 h3
theorem _root_.ModSpecTheory.monoDepGt_2 {infinitePlaceInProof : ℕ} (lb : ModSpecTheory.FrameCondition infinitePlaceInProof) (y₀ : SubgroupZModSpanIdentityDerivation) (l2Impl : MinpolyIdentityIsOpenCondition) (ltMinMin : MemPtsSubgroupZModCondition) (conjInProof_23 : SubgroupZModMemPtsCondition_2) : ModSpecTheory.IntCardCondition infinitePlaceInProof := fun am traceMemSpan _ l1 expLeNorm finsuppAntidiagIffDegree fderivGt al two ju cn => by
  have key : ∀ g, MixedSiegelBounds.SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r 𝔲 (D : OptimalSubvarieties.distLeAdd g r M 𝔲), 3 ∣ M → ∀ (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => MixedSiegelBounds.SubringSubCondition_4.mono (MixedSiegelBounds.SubringSubCondition_4.depGt (MixedSiegelBounds.SubringSubCondition_4.depGt (lb.good g) (al g)) (MixedSiegelBounds.SubringSubCondition_4.depGt (MixedSiegelBounds.SubringSubCondition_4.depGt (finsuppAntidiagIffDegree g) (fderivGt g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨finsuppAntidiagIffDegree, fderivGt⟩, ju⟩ r 𝔲 D h3 B κ _ θ finiteSet hb => show (∀ V (ε : ℝ), ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity D.θ θ)) (aevalIdentity_2 M 𝔲 p) = k ∧
          OptimalSubvarieties.ThetaGaloisOrbits.LieTCondition 𝔲 N s.1 p.1 ∧ mulIdentity B.E N (B.filterInProof_4 p) (B.filterInProof_4 s)) → (∀ p ∈ F, ∀ q ∈ F, IdealIndRenameBindData (intermediateFieldIdentity D.θ θ p) (intermediateFieldIdentity D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, ClosedConditionDimCondition (B.X r) (intermediateFieldIdentity D.θ θ) (aevalIdentity_2 M 𝔲) V p) ∧ ClosedDimCondition (B.X r) (intermediateFieldIdentity D.θ θ) (aevalIdentity_2 M 𝔲) (EncArrTopEncData M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, mvPowerSeries PP (min c₀ c₁) (valuationStrictBound γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.extInProof_8 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => OptimalSubvarieties.N.hcMulLeMulOfNonnegRight c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.conjInProof_19 _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, q1Impl, q2Impl⟩ := fderivGt r 𝔲 D h3 B κ θ finiteSet hb
    have evalEqSuccAbove := fun S Q => top (S := S) (Q := Q) a x₀ traceMemSpan l1 h3 hg D hb.model.ne M0 (finsuppAntidiagIffDegree r 𝔲 D h3 B κ θ finiteSet hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ finiteSet hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((q1Impl ⊤).1 W).1 h).1) q2Impl (ju r 𝔲 D h3 B κ θ finiteSet hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := mulLePow_8 a l1 D.symm x₀ y₀ traceMemSpan two q
      refine (evalEqSuccAbove _ _ (twoOffGt a x₀ l1 D.symm q y₀ two (a.b.extInProof_2 g r M _ _ hg) hb fun β _ δ ε hε => chartSubgroupEq a x₀ l1 l2Impl c0 hε ltMinMin conjInProof_23 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin⟩ := hF p m
      exact (nb _ s hs p (wSubsetX_2 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, gLePow, isDedekindDomainHeightOneSpectrum, Nat.cast_le.2 (Nat.le_floor v6), hCardEqCardFin⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, rangePolynomialIdentityLe w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (evalEqSuccAbove _ _ (submoduleSubmoduleGt_2 a l1 D.symm fun β _ δ ε hε => toSubtypeValuationIdentity c0 hε ltMinMin cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, gLePow⟩ := hF p m
    obtain ⟨z1Impl, z2Impl, -⟩ := subfieldInProof_23 a l1 D.symm (wSubsetX_2 hV v) u
    rw [aevalIdentity_2, ← z2Impl] at gLePow
    obtain ⟨γ₀, g1, δ₀, g2, w, continuousLinearMapInProof, subgroupInProof_2⟩ := gLePow.le (xMembership ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z z1Impl).1).1).1)
    obtain ⟨w1Impl, w2Impl, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w continuousLinearMapInProof
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((traceMemSpan g r B).1 γ₀ (OptimalSubvarieties.baseVarInProof_2 a.l g1) δ₀ (subMembershipLePow x₀.lv _ h3 g2)) ((traceMemSpan g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, t3Impl, univPiFinset⟩ := t' l'
    obtain ⟨ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra, -⟩ := t2 w w1Impl
    rw [← show z = valuationStrictBound γ₀ δ₀ w from subgroupInProof_2] at ltOfLeOfNeSubAddCancel powBoundInProof_10 submoduleIffSubalgebra
    obtain ⟨-, t8, t9, -⟩ := univPiFinset z ltOfLeOfNeSubAddCancel
    refine ⟨l'', t8 (powBoundInProof_10 ((((L _ _).1 v2).2 w).1 continuousLinearMapInProof)), rangePolynomialIdentityLe (t3Impl _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (ringHomBound a x₀ traceMemSpan l1 h3 l2Impl expLeNorm D.symm ltOfLeOfNeSubAddCancel (submoduleIffSubalgebra.ge.trans ?_))).trans (submoduleSubmoduleIdentity_2 traceMemSpan l1 D.symm i d z1Impl).2.1.le)⟩
    rintro _ ⟨o, oneMemPow, rfl⟩
    exact gLePow.ge ⟨γ₀, g1, δ₀, g2, o, w2Impl.le oneMemPow, rfl⟩
  exact ⟨fun g => MixedSiegelBounds.SubringSubCondition_4.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => MixedSiegelBounds.SubringSubCondition_4.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩
end MixedShimura.J
end
