import P.SiegelModularVarieties.ThetaValueFields.AnalyticAtGt
import P.SiegelModularVarieties.ThetaValueFields.HaveINeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.GaloisOrbitLemmas.PbImpl Metric
open SiegelModularVarieties.IntegralClosureBounds (PtsMatrixCondition aMembershipSubringMembershipMem valInProof commutesSubgroupEquivEq injectiveInProof_14)

theorem isIntegralInProof_42 {R A κ : Type} [CommRing R] [CommRing A] (j : R →+* A) {x : κ → A} (hx : ∀ k, j.IsIntegralElem (x k))
    {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : A} (e : p.eval₂ (aeval x).toRingHom a = 0) :
    j.IsIntegralElem a := by
  letI := j.toAlgebra
  refine isIntegral_trans (A := integralClosure R A) a ⟨p.map (aeval fun k => ⟨x k, hx k⟩).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← e]
  exact congrArg (p.eval₂ · a) (ringHom_ext' (RingHom.ext_int _ _) fun c => by simp)

theorem subgroupInProof_5 (extInProof_30 : SiegelModularVarieties.IdealMvPolynomialCondition_4) (hP1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (hX : mvPolynomialInProof_2.CastGtContinuousOnCondition) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : CardZModCondition C m}
    {g : MatrixMvPolynomialMatrixZeroLocus} {Λ : Ls C ζ m₀ l Y'} {R : PrImpl D g} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (submoduleInProof_26 g n m)} {Γ : Subgroup (submoduleAddSubmonoid g)} (G : subgroupInProof_3 Λ L)
    (hU : ∀ j a, G.U j a ∈ subringInProof_12 T) (evalEqFderiv : MvPolynomialSubmoduleSubgroupData I ζ T ξ Y J R 𝒮 Γ) (hspImpl : ∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, SpanIffSubringCondition I G T ξ R (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : L ≃ₐ[submoduleMatrix_5 T] L) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, SpanIffSubringCondition I G T ξ R (fun a => G.j (s a)) p := by
  classical
  obtain ⟨hT, hξ⟩ := evalEqFderiv.bas
  let x : Fin m ⊕ Bool × Λ.A → L := Sum.elim ξ fun k => G.U k.1 k.2
  let f : ZModTailDistSigData g (Fin m) → Fin m ⊕ Bool × Λ.A → ℂ := fun q => Sum.elim q.2 fun k => Λ.U I.c₀ (R.pt k.1 q.1) k.2
  have hx : ∀ k, x k ∈ subringInProof_12 T := Sum.forall.2 ⟨hξ, fun k => hU _ _⟩
  let cls : Γ → Bool → Λ.G := fun γ b => Λ.ι (R.ρ b γ)
  have hAevalIdentity_7 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (inrIdentity γ.1 p.2) = f (inrIdentity δ.1 p.2) := fun γ δ e p hp =>
    funext (Sum.forall.2 ⟨fun _ => rfl, fun k => congrFun ((submoduleIdentity_30 evalEqFderiv hp γ k.1).trans ((congrArg (Λ.mapDomainEqDegree ·⁻¹ _)
      (congrFun e k.1)).trans (submoduleIdentity_30 evalEqFderiv hp δ k.1).symm)) k.2⟩)
  have logHeightLeFinrank : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvPolynomialInProof_16 (mvPolynomialInProof_26 J))) =
      eval (padicIntDistinct w) (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) := fun w => eval_rename _ _ _
  have algebraMapInProof_149 : ∀ w : Option (Fin n) → ℂ, padicIntDistinct (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (finSuccEquivIff.2 fun _ => rfl).symm
  let φ' : subringInProof_12 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (subringInProof_12 T).subtype
  have hvImpl : ∀ a ∈ subringInProof_12 T, val φ' a = G.j (s a) := fun a ha => valInProof φ' ha
  obtain ⟨q, hq, e⟩ := valuationBound_36 extInProof_30 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)))
    {a | ∃ q, (padicIntDistinct a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := evalEqFderiv.evalEqFderiv.2.1.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [algebraMapInProof_149], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [logHeightLeFinrank]; exact (evalEqFderiv.evalEqFderiv.1.mem _ hq).1)
    (fun finsuppStrictBound h0 => by
      rw [logHeightLeFinrank] at h0
      obtain ⟨r, hr, 𝓑, b0Impl, b1Impl, b2Impl⟩ := evalEqFderiv.evalEqFderiv.1.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (inrIdentity (Function.invFun cls c).1 (t (padicIntDistinct w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ b0Impl, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (b1Impl t ht).2 (padicIntDistinct w) (ballMembership_4 hr hw)
        have hm' := fun w hw => evalEqFderiv.evalEqFderiv.1.intermediateFieldAlgebraicNumbers _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (padicIntDistinct (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (padicIntDistinct w)) w :=
          ((b1Impl t ht).1 _ (ballMembership_4 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => inrIdentity (Function.invFun cls c).1 (t (padicIntDistinct w))) w :=
          (DifferentiableAt.comp (g := submoduleInProof_13 (Function.invFun cls c).1) (f := fun w => (t (padicIntDistinct w)).1) w
            ((MonodromyFramework.exactsSubmoduleIdentity g _).2 _ (memOneMemMem evalEqFderiv (hm w hw))).1.differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) w
            (analyticAtGt_22 hX R (memOneMemMem evalEqFderiv (hm' w hw)) Λ ((evalEqFderiv.pts _ (hm' w hw)).1.2 b).2.1 a).differentiableAt d2.fst
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := b2Impl _ hq (ballMembership_4 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = inrIdentity γ (t (padicIntDistinct a.1)) from e']
        exact hAevalIdentity_7 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (padicIntDistinct a.1, t (padicIntDistinct a.1)) ((b1Impl t ht).2 _ (ballMembership_4 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, primrecGtUnpair, u4⟩, hφ⟩ := hspImpl _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (finSuccEquivIff.1 (rfl : padicIntDistinct a.1 = padicIntDistinct a.1) i).trans (finSuccEquivIff.1 u1 i).symm
      · exact Sum.forall.2 ⟨primrecGtUnpair, fun k => (u4 _ _).symm⟩)
    φ' (fun b hb => by rw [hvImpl b (aMembership_14 hb), hs b hb])
    (by
      have e1 : (eval (padicIntDistinct fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (mvPolynomialInProof_8 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [padicIntDistinct, mvPolynomialInProof_8, hvImpl _ (aMembershipSubringMembershipMem T i), commutesSubgroupEquivEq]
      rw [logHeightLeFinrank]
      have hJ0Impl : J ≠ 0 := fun hJ0Impl => evalEqFderiv.nd.1 (by rw [hJ0Impl]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) hJ0Impl ?_
      refine injectiveInProof_14 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (MvPolynomial.X 0 * J)).symm.trans h0)
  exact ⟨_, hq, congrArg padicIntDistinct (funext fun i => hvImpl _ (aMembershipSubringMembershipMem T i)), fun i => (congrFun e (.inl i)).symm.trans (hvImpl _ (hξ i)),
    fun j a => (hvImpl _ (hU j a)).symm.trans (congrFun e (.inr (j, a)))⟩

theorem mvPolynomialEqAeval_2 (hC : MonodromyFramework.MvPolynomialSubgroupCondition_15) (hX : mvPolynomialInProof_2.CastGtContinuousOnCondition) (hE : PtsMatrixCondition) (extInProof_30 : SiegelModularVarieties.IdealMvPolynomialCondition_4) (hP1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) : SubringCharZeroCondition_3 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ m₀ l Y' Λ evalEqFderiv p₀ hp₀ hind => ?_⟩
  classical
  obtain ⟨hT, hξ⟩ := evalEqFderiv.bas
  haveI : Nontrivial (PbImpl.subringInProof_2 𝒮) := (mvPowerSeriesCoeff ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (PbImpl.subringInProof_2 𝒮) := ⟨fun {a b} e =>
    let ⟨F, hF, iooCarrier⟩ := a.2
    let ⟨G, hG, hDLeG⟩ := b.2
    (hC _ _ _ _ _ _ evalEqFderiv.evalEqFderiv.1 evalEqFderiv.evalEqFderiv.2.1.isPreconnected F G fun p k => ⟨hF p k, hG p k, (congrArg₂ (· * ·) (iooCarrier ⟨p, k⟩)
      (hDLeG ⟨p, k⟩)).symm.trans (congrArg (mvPowerSeriesCoeff ⟨p, k⟩) e)⟩).imp (fun h => aEqB_27 fun p => (iooCarrier p).trans (h p p.2))
        fun h => aEqB_27 fun p => (hDLeG p).trans (h p p.2)⟩
  haveI := NoZeroDivisors.to_isDomain (PbImpl.subringInProof_2 𝒮)
  let W : Fin (n + 1) → PbImpl.subringInProof_2 𝒮 := fun i => subringInProof_180 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let mvPowerSeriesDegree : MvPolynomial (Fin (n + 1)) ℚ →+* PbImpl.subringInProof_2 𝒮 := eval₂Hom ((coeffEqSupport 𝒮).comp (algebraMap ℚ ℂ)) W
  have hValuationLeOne_2 : ∀ p : 𝒮, (mvPowerSeriesCoeff p).comp mvPowerSeriesDegree = mvPolynomialInProof_87 fun i => p.1.1 (finSuccEquiv n i) := fun p => hom_ext_of_comp_eq fun i => by
    rw [mvPolynomialIdentity_55, RingHom.comp_apply, eval₂Hom_X']; rfl
  have subtypeRange : ∀ i, mvPowerSeriesDegree.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((coeffEqSupport 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact mvPowerSeriesDegree.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → mvPowerSeriesDegree.IsIntegralElem (coeffEqSupport 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map MvPolynomial.C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (mvPowerSeriesDegree.comp MvPolynomial.C) ((coeffEqSupport 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let matrixInProof_32 : Fin m → PbImpl.subringInProof_2 𝒮 := fun i => subringInProof_180 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, mvPowerSeriesDegree.IsIntegralElem (matrixInProof_32 i) := fun i => by
    obtain ⟨q, hq, e⟩ := mvPolynomialIff_7.1 (hξ i)
    refine ⟨q, hq, aEqB_27 fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := evalEqFderiv.pts p p.2
    rw [Polynomial.hom_eval₂, hValuationLeOne_2, map_zero, ← funext (finSuccEquivIff.1 e1), show mvPowerSeriesCoeff p (matrixInProof_32 i) = val φ (ξ i) from e2 i]
    exact evalEqZero_18 φ (hξ i) e
  let U : Bool → Λ.A → PbImpl.subringInProof_2 𝒮 := fun b a => subringInProof_180 (fun p => Λ.U I.c₀ (R.pt b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt b v) a) (analyticAtGt_22 hX R (memOneMemMem evalEqFderiv hp) Λ ((evalEqFderiv.pts p hp).1.2 b).2.1 a)
      (analyticAt_fst.comp analyticAt_snd)
  have iU : ∀ b a, mvPowerSeriesDegree.IsIntegralElem (U b a) := fun b a => by
    obtain ⟨q, q1Impl, q2Impl⟩ := Λ.small I.c₀
    refine isIntegralInProof_42 mvPowerSeriesDegree (fun c => iX (I.u b c)) q1Impl.1 (aEqB_27 fun p => ?_)
    obtain ⟨a1, a2, a3⟩ := (evalEqFderiv.pts p p.2).1.2 b
    rw [Polynomial.hom_eval₂, map_zero, ← q2Impl _ a1 a2 a]
    exact congrArg (q.eval₂ · _) (ringHom_ext' (RingHom.ext_int _ _) fun c =>
      (congrArg (mvPowerSeriesCoeff p) (aeval_X (fun c => matrixInProof_32 (I.u b c)) c)).trans ((a3 c).trans (aeval_X _ c).symm))
  obtain ⟨isIntegralInProof_181, φ₀, e1, e2⟩ := evalEqFderiv.pts p₀ hp₀
  have linearIndependentInProof_55 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := intermediateFieldEqAlgebraMap hT φ₀ (by rw [funext (finSuccEquivIff.1 e1)]; exact linearIndependentInProof_55)
  have hjT : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (aMembershipSubringMembershipMem T i)).trans (finSuccEquivIff.1 e1 i)
  have hSpecMapIdentity : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := isIntegralElemInProof_2 hE hT.1 mvPowerSeriesDegree (mvPowerSeriesCoeff ⟨p₀, hp₀⟩) j (by
    rw [hValuationLeOne_2]; exact hom_ext_of_comp_eq fun i => by rw [mvPolynomialIdentity_55, RingHom.comp_apply, mvPolynomialIdentity_55, hjT])
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : subgroupInProof_3 Λ L := ⟨V, j, (R.pt · p₀.2.1)⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, SpanIffSubringCondition I G T ξ R (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (mvPowerSeriesCoeff ⟨p, hp⟩)
    exact ⟨ψ, ⟨finSuccEquivIff.2 fun i => hψ _ (subtypeRange i) _ (hjT i), fun i => (hψ _ (iX i) _ (hSpecMapIdentity i)).symm,
      fun b a => hψ _ (iU b a) _ (v2 b a)⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, v2⟩, ⟨finSuccEquivIff.2 hjT, fun i => (hSpecMapIdentity i).symm, v2⟩, fun p hp => (h3 p hp).imp fun _ => And.left,
    fun p hp e => ?_, subgroupInProof_5 extInProof_30 hP1 hX G v1 evalEqFderiv h3⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext hSpecMapIdentity]; exact isIntegralInProof_181
  · obtain ⟨ψ, ⟨u1, primrecGtUnpair, wittVector⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := intermediateFieldEqAlgebraMap hT ψ (by rw [funext (finSuccEquivIff.1 u1), e]; exact linearIndependentInProof_55)
    obtain ⟨s, hs⟩ := algebraicNumbersIdentity_3 hT j j' fun i => by rw [hj' _ (aMembershipSubringMembershipMem T i), finSuccEquivIff.1 u1 i, e, hjT]
    have k : ∀ a ∈ subringInProof_12 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (aMembership_14 h)).trans (ha a h)),
      finSuccEquivIff.2 fun i => (k _ (aMembershipSubringMembershipMem T i)).trans (finSuccEquivIff.1 u1 i), fun i => (primrecGtUnpair i).trans (k _ (hξ i)).symm,
      fun b a => (k _ (v1 b a)).trans (wittVector b a)⟩

end PureShimura.H.E
