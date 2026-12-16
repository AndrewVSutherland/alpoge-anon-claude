import P.SiegelSubdomainBounds.SubdomainZilberPink.Pair
set_option autoImplicit false
namespace SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
open Matrix Set SubdomainZilberPink.ColIdentityBallData SubdomainZilberPink.IsDomainHenselianLocalRingCondition SubdomainZilberPink.BijectiveFderivCondition
open SiegelModularVarieties (Pt matrixSymplecticGroup Lie existsSurjectiveMapRingHom pNeEval adjoinLeSubmodule minpolyIdentity subDep fixedFieldMemIcc univSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem countableLie_2 (g : ℕ) : Countable (Lie g) := by
  have : Countable (matrixSymplecticGroup g ℚ) := inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
  have : Countable (Submodule ℚ (matrixSymplecticGroup g ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (matrixSymplecticGroup g ℚ) => Submodule.span ℚ (s : Set (matrixSymplecticGroup g ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem singleMembership (o : Top.subgroupRingAut) (hF : SiegelModularVarieties.IdealMvPolynomialCondition_4) (H : subringConditionYPairCondition_2.filterInProof_5) (mod : SiegelModularVarieties.CharZeroCardCondition) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (del : LieCoreConditionCondition) (cl : IsDomainHenselianLocalRingCondition) (dom : IsAlgClosedDenCondition)
    (main : QuantitativeImpl) (g : ℕ) (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) (j : G → Pt g → ℂ) (w : ℕ)
    (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) (Λ : Subgroup G) (fin : Λ.FiniteIndex) : SiegelModularVarieties.F.EmptyClosedUnionDimData (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) ∧
    ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ZilberPinkHolds (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) (ArithmeticActionCondition 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (minpolyIdentity 𝔥 τ) := by
  obtain ⟨M, m0, hM⟩ := (o.zp g).depGt (Top.isDedekindDomainNeIsIntegral o.l1 o.l2Impl del d)
  obtain ⟨⟨𝒯, l, hN, hS, -⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨Λ₀, le, Δ, P⟩ := comapEqValuation st fin
  have zp := fun τ t => main g 𝔥 G a j w d τ t _ ((((o.l1 g).1 τ t.1).2.2.2.2 _).2 rfl)
  obtain ⟨τ₀, t₀⟩ := d.ne
  have inv := (o.a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨supportEqUpdate, genIdentity⟩ := transitionMapImpl (D := existsSurjectiveMapRingHom 𝔥) (S := fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥)) (𝓕' := formsImpl 𝔥 a j w ⊤) o.n1 hN
    (generalPosition_4 p2 (mod g M 𝒯 l)) (hS.1 _ ⟨𝔥, d.ne, rfl⟩).1 (fun x u => ⟨1, one_mem _, x, u, arithmeticActionEqEval.symm⟩)
    (fun _ ⟨s, u, y, v, e⟩ => ⟨y, v, fun Z z => ⟨fun b => (inv Z z).subset ⟨s⁻¹, inv_mem u, _, b, by
      rw [e, BijectiveFderivCondition.invMemInvMulCancelEq _ v.1]⟩, fun b => (inv Z z).subset ⟨s, u, y, b, e⟩⟩⟩)
    emptyIffIsAlgebraic closedForms fun W h => ((cl g 𝔥 G a j w G₀ M 𝒯 st ⊤ le_top W).1 h).1
  have c := valuationIdentity_6 d P.inlEqMvPolynomial P.fin
  have n := c.noeth supportEqUpdate (zp τ₀ t₀).1.2.2.2.1.bddAbove
  have := countableLie_2 g
  have s3Impl : SiegelModularVarieties.F.ClosedConditionIsLeastCondition (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ₀) (ArithmeticActionCondition 𝔥 a Λ₀) := natDegreeEqZeroLocus (c.gen o.n1 n genIdentity)
    ((countable_range fun 𝔨 : Lie g => inrBound a Λ₀ (existsSurjectiveMapRingHom 𝔨)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨𝔨, k1Impl, ⟨x, k2Impl⟩, rfl⟩
      obtain ⟨lieComap, b1Impl, b2Impl⟩ := (o.dimInProof_5 g x).1 𝔨 k2Impl
      obtain ⟨b3Impl, b4Impl, -⟩ := (o.dimInProof_5 g x).2.1 lieComap b1Impl
      have pointSubmoduleLePow := Top.generalPositionDominates k1Impl
      rw [← b2Impl, b4Impl] at pointSubmoduleLePow ⊢
      exact mvPolynomialEqAeval_2 hF H st P b3Impl pointSubmoduleLePow) fun p u => by
      obtain ⟨m1, prodEqMul⟩ := (o.logLeMul g).2.2.2.2 p u.1
      have maxLeMaxRightMap : ∀ 𝔨 : Lie g, p ∈ existsSurjectiveMapRingHom 𝔨 → subDep p ≤ 𝔨 := fun 𝔨 ⟨_, Y, v, y⟩ =>
        prodEqMul 𝔨 ((((o.l1 g).1 p u.1).2.2.2.2 Y).1 y ▸ v)
      have modelInProof := (((o.dimInProof_5 g p).2.1 _ m1).2.2.2.1 p).2 m1
      refine ⟨inrBound a Λ₀ (existsSurjectiveMapRingHom (subDep p)), ⟨⟨_, maxLeMaxRightMap 𝔥 u, ⟨p, modelInProof⟩, rfl⟩, 1, one_mem _, p, modelInProof, (d.mul p u).1.symm⟩, ?_⟩
      rintro _ ⟨⟨𝔨, k1Impl, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨lieComap, -, b⟩ := dom g 𝔥 G a j w d γ 𝔨 k1Impl
      obtain ⟨z, t'', rfl⟩ := b.ge (Top.generalPositionDominates (maxLeMaxRightMap lieComap (b.le ⟨x, t, e.symm⟩)) t')
      exact ⟨δ * γ, mul_mem v' v, z, t'', (endMulApply d _ _ (Top.generalPositionDominates k1Impl t'')).symm⟩
  have op := c.opt o.n1 n (fun S h γ _ => domTop d dom P.inlEqMvPolynomial h γ) (isSymmPowBound d le_top) s3Impl (zp τ₀ t₀).2.1
  obtain ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := o.q _ G a Λ (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ₀) (formsImpl 𝔥 a j w Λ) _ (ArithmeticActionCondition 𝔥 a Λ) n
    (valuationIdentityNormal d Λ) (fun W h => ⟨(c.arrGt W h).1.subset fun _ ⟨γ, _, e⟩ => ⟨γ, trivial, e⟩, fun γ _ => c.mv W h γ⟩)
    (impMvPolynomial d P.inlEqMvPolynomial P.fin le) (fun S h γ _ => domTop d dom P.inlEqMvPolynomial h γ) (isSymmPowBound d le) s3Impl
  have hu : ∀ W, isGaloisLeFinrank (fun p q => ∃ γ ∈ Λ, q = a γ p) W = inrBound a Λ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩
  refine ⟨q1Impl, fun τ t => ⟨⟨fun x u => ?_, fun W h => (hu W).trans ((impMvPolynomial d P.inlEqMvPolynomial P.fin le W).1 h).2, q4Impl.1, ?_, q4Impl.2⟩,
    q5 op, o.n2Impl _ _ _ _ q1Impl q4Impl (q5 op)⟩⟩
  · obtain ⟨b1Impl, b2Impl, -⟩ := (o.dimInProof_5 g x).2.2.2 u.1
    have s := singleton_subset_iff.2 u
    rw [hu, ← inrBoundBound_2 d le s, ← b2Impl]
    exact q2Impl _ (mvPolynomialEqAeval_2 hF H st P b1Impl (b2Impl.le.trans s))
  · rw [show chains _ _ _ = _ from q3Impl.trans
      (monotoneIdentity c.cl o.n1 n c.act c.arrGt (inrBoundSubsetX c.act subset_rfl)).symm]
    exact (zp τ t).1.2.2.2.1

end SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
