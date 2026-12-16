import P.MixedShimuraVarieties.MixedSiegelBounds.HImageDisjoint
import P.MixedShimuraVarieties.MixedSiegelBounds.CountableSubfield
import P.MixedShimuraVarieties.MixedSiegelBounds.ExistsNontriviallyNormedFieldIs
import P.SiegelModularVarieties.UniformOptimalBounds.AMemAlgebraicClosure

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.matrixInProof_45.SubmoduleCondition
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds OptimalSubvarieties.C OptimalSubvarieties.matrixInProof_45.submoduleInProof_90
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

theorem overRename {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := specIff.1 h
  specIff.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem renameRenameIsHomogeneousSubset {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (ι : κ → κ') (h : ∀ T k, θ T k = θ' T (ι k))
    (K : Subfield ℂ) : F.mvPolynomialIsHomogeneous_3 θ K ⊆ F.mvPolynomialIsHomogeneous_3 θ' K := by
  rintro _ ⟨n, P, a, b, rfl⟩
  exact ⟨n, rename ι P, a.rename_isHomogeneous, overRename b ι, funext fun T => by
    rw [eval_rename]; exact congrArg (eval · P) (funext (h T))⟩

theorem isAlgebraicAdjoin_9 {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t :=
  let ⟨P, a, b⟩ := ht
  ⟨P.map (Subfield.inclusion h), Polynomial.map_ne_zero a, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact b⟩

theorem xIdentity_106 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ detIdentity_2 K x :=
  le_sup_right (a := K) (Subfield.subset_closure ⟨c₀, c, rfl⟩)

theorem isAlgebraicAlgebraMapXIdentity {κ κ' : Type} {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ} (h : ∀ c₀ c, ∃ d₀ d, y c / y c₀ = x d / x d₀) :
    IsAlgebraicDetIdentityCondition K x y := fun c₀ c => by
  obtain ⟨d₀, d, e⟩ := h c₀ c
  rw [e]
  exact isAlgebraic_algebraMap (⟨_, xIdentity_106 K x d₀ d⟩ : detIdentity_2 K x)

variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2)
include l in
theorem botBound (𝔥 : Lie (g + r)) : detNeAlgebraMap g ⊥ ≤ 𝔥 := fun A h => by
  obtain ⟨S, hS, rfl⟩ := ((l.extInProof_7 g r).2.2.1 ⊥ A).1 h
  rw [(Submodule.mem_bot ℚ).1 hS, show analyticAtIdentity (0 : ℚ) (0 : matrixSymplecticGroup g ℚ) (0 : subringInProof_9 g r ℚ) 0 = 0 by simp [analyticAtIdentity, detEqFromCols]]
  exact 𝔥.zero_mem

include G l k b
theorem valGt : SubmoduleValuationConditionCondition := by
  intro good alg pr g M lv
  have addLePow_2 := lv.mono (show 6 ≤ 7 by norm_num) le_rfl
  have hg := (good g M addLePow_2).good
  have key : ∀ r, ∃ D : distLeAdd g r M ⊥, (∀ K : Subfield ℂ, F.mvPolynomialIsHomogeneous_3 (co M) K = F.mvPolynomialIsHomogeneous_3 D.θ K) ∧
      ∀ K, ∀ T ∈ detEqUniv g r, finrankLeMinpoly K (D.θ T) = finrankLeMinpoly K (co M T) := fun r => by
    obtain ⟨finiteSet, md'⟩ := (b.conjInProof_5 g r M _ _ hg).1
    have submoduleInProof_8 := b.extInProof_2 g r M _ _ hg
    obtain ⟨D, e, -, d⟩ := MixedSiegelBounds.BaseSubalgebraCondition.matrixGt_7 l.extInProof_3 submoduleInProof_8 md'
    have d' : ∀ T i, co M T i = D.θ T (e.symm i) := fun T i => by rw [d, e.apply_symm_apply]
    exact ⟨D, fun K => (renameRenameIsHomogeneousSubset _ d' K).antisymm (renameRenameIsHomogeneousSubset _ d K), fun K T t =>
      (unfoldAlgebraicIndependentLe k.hRK (finsuppSupportedIUnionNe submoduleInProof_8 t) (D.evalIffFilter t) (isAlgebraicAlgebraMapXIdentity fun c₀ c => ⟨_, _, by rw [d, d]⟩)).antisymm
        (unfoldAlgebraicIndependentLe k.hRK (D.evalIffFilter t) (finsuppSupportedIUnionNe submoduleInProof_8 t) (isAlgebraicAlgebraMapXIdentity fun c₀ c => ⟨_, _, by rw [d', d']⟩))⟩
  refine ⟨⟨hg, fun r 𝔥 T a => ?_, fun r K hK p hp => ?_⟩, fun r 𝔥 T a => ?_⟩
  · obtain ⟨D, e, -⟩ := key r
    have al : D.AlgImpl := alg g M addLePow_2 r ⊥ D
    have s : D.subMembershipSubalgebra _ := ⟨𝔥, T, a, botBound l 𝔥, rfl⟩
    have e1 : F.isHomogeneousIdentity (co M) = D.isHomogeneousIdentity := e ⊤
    rw [submoduleInProof_32, zilberPinkConjectureEqToL, e1, e]
    exact ⟨(al.1.sub _ s).1, by simpa using al.2 𝔥 T a (botBound l 𝔥), distLeAdd.closedAlgebraicNumbers G al.1 s⟩
  · obtain ⟨D, e, erImpl⟩ := key r
    have al : D.AlgImpl := alg g M addLePow_2 r ⊥ D
    have e1 : F.isHomogeneousIdentity (co M) = D.isHomogeneousIdentity := e ⊤
    have e2 : prodIdentity_3 M K p = D.detLog K p := by rw [prodIdentity_3, F.detLog, e]; rfl
    have e3Impl := distLeAdd.aevalIdentityEqMinpolyIdentity l al hp
    rw [finrank_bot, add_zero, lieInProof_2, sup_eq_left.2 (botBound l _)] at e3Impl
    obtain ⟨d0, q, -⟩ := b.conjInProof_4 g r M _ _ hg ⊥ D
    simp only [submoduleInProof_32, zilberPinkConjectureEqToL, differentiableOnGtEval, e1, e2, sd, ← e3Impl, ← erImpl K p hp]
    exact ⟨((G.f.binaryPolynomial _ _ _ D.θ D.𝒯 D.model).2 d0 K hK p hp).1, ((q K).2.2 p hp).2.2.1 hK,
      ((G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 K hK p hp).2⟩
  · have submoduleInProof_8 := b.extInProof_2 g r M _ _ hg
    obtain ⟨𝔮, s1, s2, s3Impl⟩ := factorialBound l a
    obtain ⟨lieInProof_139, subInProof_23, -, sl, -⟩ := l.hSLImpl g r 𝔮 𝔥 ⊥ T s1 s2 s3Impl (botBound l 𝔥)
    obtain ⟨a', w, s4Impl, -⟩ := sl.ex T s1
    obtain ⟨𝒬, h1, h2⟩ := (pr g M lv r 𝔮 𝔥 lieInProof_139 subInProof_23 T a' sl s1 w s4Impl).2
    have r1 := uNeFinrank G l k b.hB1 submoduleInProof_8 a b.conjInProof hg sl (botBound l 𝔥) s1 w s4Impl h1 h2
    have toXInProof := countableDetIdentity F.AlgebraicNumbersImpl (co M a')
    refine ⟨{h ∈ F.isHomogeneousIdentity (co M) | ∀ y ∈ submoduleSubmodule 𝔥 T, h y = 0}, fun _ h => h.1, Set.Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨γ, hγ, y, hy, rfl⟩
      exact ⟨arithmeticActionMembership G l (baseVarInProof_2 l hγ) hy.1, fun h m => (evalIff_2 m.1 (((submoduleInProof_8.mem γ).1 hγ).2 y hy.1)).2 (m.2 y hy)⟩
    · obtain ⟨z, hz, p⟩ := inlMemCone G l k b.hB1 submoduleInProof_8 a _ r1 _ (submoduleInProof_8.off y hy.1) fun n P h z =>
        hy.2 _ ⟨⟨n, P, h, fun _ => trivial, rfl⟩, z⟩
      obtain ⟨γ, hγ, e⟩ := submoduleInProof_8.sep z hz.1 y hy.1 p
      exact ⟨γ, hγ, z, hz, e⟩

omit l in
theorem goodMaxIdentity (fromBlocksIdentity : CharZeroGeneralTypeCondition) : MatrixAlgebraicNumbersCondition := by
  refine ⟨fun g r M M' L L' d T t c₀ c => ?_, fun g₁ r₁ g r M K L₁ L s hs T t => ?_⟩
  · have M0 := L'.good.maxIdentity.1
    obtain ⟨ι, hι⟩ := (fromBlocksIdentity g r 0 M).2 M' M0 d
    have submoduleInProof_8 := b.extInProof_2 g r M _ _ L.good
    refine (G.f.coeffX_4 _ (countableDetIdentity F.AlgebraicNumbersImpl (co M T))).2.1 _ ((Set.countable_range fun γ : submoduleAddSubmonoid (g + r) =>
      co M' (arithmeticActionImpl γ.1 T) c / co M' (arithmeticActionImpl γ.1 T) c₀).mono ?_)
    rintro _ ⟨σ, fx, rfl⟩
    obtain ⟨T', u, -, -, t', p⟩ := b.conjInProof g r M' M0 L'.good.overSpec σ
      (fx _ (le_sup_left (a := F.AlgebraicNumbersImpl) (powMemAlgebraicNumbers M0))) T t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (finsuppSupportedIUnionNe submoduleInProof_8 t)
    have h1 : σ (co M T i) ≠ 0 := (map_ne_zero σ).2 hi
    obtain ⟨γ, -, rfl⟩ := submoduleInProof_8.sep T t T' t' (by
      obtain ⟨s, s0, e⟩ := p
      refine ⟨s * (σ (co M T i) / co M T i), mul_ne_zero s0 (div_ne_zero h1 hi), funext fun j => ?_⟩
      have := fx _ (xIdentity_106 F.AlgebraicNumbersImpl (co M T) i j)
      rw [map_div₀, div_eq_iff h1] at this
      rw [hι, e, Pi.smul_apply, Pi.smul_apply, ← hι, this, smul_eq_mul, smul_eq_mul]
      ring)
    exact ⟨γ, (invNeZeroDivEqInvMul_2 p c₀ c).trans (map_div₀ σ _ _).symm⟩
  · obtain ⟨π₁, π₂, e, injectiveIdentity⟩ := (b.hB1 g r).2 g₁ r₁ M
    have m₁ := b.extInProof_2 g₁ r₁ M _ _ L₁.good
    have m := b.extInProof_2 g r M _ _ L.good
    obtain ⟨c₁, h₁⟩ := (m₁.off s hs).2 none
    obtain ⟨c₂, h₂⟩ := (m.off T t).2 none
    choose u u1 primrecGtUnpair using fun x => injectiveIdentity x (none, c₂) (Or.inr rfl)
    choose v v1 v2 using fun x => injectiveIdentity (none, c₁) x (Or.inl rfl)
    have z : co M (boundedDegreeMembership s T) ≠ 0 := fun z => mul_ne_zero h₁ h₂ (by
      simpa only [e s hs T t, u1, primrecGtUnpair, Pi.zero_apply] using congrFun z (u (none, c₁)))
    have a1 := (k.hRK _ _ K _ _ (finsuppSupportedIUnionNe m₁ hs) z).2.1
    rw [((k.hRK _ _ K _ _ z (finsuppSupportedIUnionNe m₁ hs)).2.2.1).1 (isAlgebraicAlgebraMapXIdentity fun c₀ c => ⟨u c₀, u c, by
      simp only [e s hs T t, u1, primrecGtUnpair, mul_div_mul_right _ _ h₂]⟩)] at a1
    have a2 := unfoldAlgebraicIndependentLe k.hRK (K := detIdentity_2 K (co M s)) z (finsuppSupportedIUnionNe m t) (isAlgebraicAlgebraMapXIdentity fun c₀ c => ⟨v c₀, v c, by
      simp only [e s hs T t, v1, v2, mul_div_mul_left _ _ h₁]⟩)
    omega

omit G l k b in
theorem countableLie (n : ℕ) : Countable (Lie n) := by
  have : Countable (Submodule ℚ (matrixSymplecticGroup n ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (matrixSymplecticGroup n ℚ) => Submodule.span ℚ (s : Set (matrixSymplecticGroup n ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem low (hb : CharZeroGeneralTypeCondition) (fb : AddSubgroupCondition_8) (differentiableOnIdentity : MatrixAlgebraicNumbersCondition) : SubringSubCondition_3 := by
  intro g r j M M' V K c₀ I n p L analyticAtEqDet L' naturalInProof_57 d hV toXInProof hSubmoduleBound cVImpl hn hp ind
  induction j with
  | zero => simp
  | succ j ih =>
    have i0 := ih (Fin.init p) (fun i h => naturalInProof_57 i (by omega)) (fun i => hp _)
      (ind.comp (Prod.map Fin.castSucc id) ((Fin.castSucc_injective j).prodMap fun _ _ h => h))
    obtain ⟨ι, hι⟩ := (hb g r 0 M).2 M' L'.good.maxIdentity.1 d
    have submoduleInProof_8 := b.extInProof_2 g r M _ _ L.good
    have mb' := b.extInProof_2 g r M' _ _ L'.good
    obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := (b.conjInProof_5 g r M _ _ L.good).1
    obtain ⟨finiteSet, modelInProof_6⟩ := (b.conjInProof_5 g r M' _ _ L'.good).1
    obtain ⟨-, -, -, n1, n2Impl⟩ := G.f.submoduleMatrix_13 _ _ _ (G.f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1
    have sV : V ⊆ detEqUniv g r := by
      obtain ⟨_, -, rfl⟩ := cVImpl
      exact fun _ h => h.1
    have pxImpl := fun i => sV (hp i).1
    obtain ⟨π, hπ⟩ := (hb g r j M').1
    obtain ⟨hs, mvPolynomialSubring⟩ := hπ (Fin.init p) fun i => pxImpl _
    show _ ≤ sd (boundedDegreeMembership (fromBlocksIdentity j (Fin.init p)) (p (Fin.last j)))
    generalize fromBlocksIdentity j (Fin.init p) = s at hs mvPolynomialSubring i0
    let y : Fin (j + 1) → Fin (zilberPinkConjectureEqToL M V) → ℂ := fun i a => F.totalDegreeEqAeval (co M) c₀ (p i) (I a)
    let F₀ := (IntermediateField.adjoin K (Set.range fun x : Fin j × Fin (zilberPinkConjectureEqToL M V) => y x.1.castSucc x.2)).toSubfield
    have ContainsSpecialLinearIsGalois : K ≤ F₀ := fun x h => IntermediateField.algebraMap_mem _ (⟨x, h⟩ : K)
    have cF : Countable F₀ := Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le ((Set.countable_range _).union (Set.countable_range _)).le_aleph0 le_rfl))
    obtain ⟨K₁, e₁⟩ : ∃ K₁, K₁ = (algebraicClosure F₀ ℂ).toSubfield := ⟨_, rfl⟩
    have c₁ : Countable K₁ := e₁ ▸ SiegelOptimalBounds.subalgebraInProof_13.countableAlgebraicClosure F₀
    have a₁ : IsAlgClosed K₁ := e₁ ▸ SiegelOptimalBounds.subalgebraInProof_13.isAlgClosedAlgebraicClosure F₀
    have k₁ : K ≤ K₁ := e₁ ▸ fun x h => IntermediateField.algebraMap_mem _ (⟨x, ContainsSpecialLinearIsGalois h⟩ : F₀)
    have i1Impl : AlgebraicIndependent K₁ (y (Fin.last j)) := by
      rw [e₁]
      refine (IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 ?_).2).algebraicClosure
      convert ind.comp (Sum.elim (fun a => (Fin.last j, a)) (Prod.map Fin.castSucc id))
        (Function.Injective.sumElim (Prod.mk_right_injective _) ((Fin.castSucc_injective j).prodMap fun _ _ h => h)
          fun a x h => (Fin.castSucc_lt_last x.1).ne' (congrArg Prod.fst h)) using 1
      funext x
      cases x <;> rfl
    have m1 : ∀ (i : Fin j) c, co M (p i.castSucc) c / co M (p i.castSucc) c₀ ∈ K₁ := fun i c => by
      rw [e₁]
      refine SiegelOptimalBounds.subalgebraInProof_13.aMemAlgebraicClosure_2 (y i.castSucc)
        (fun x h => isAlgebraic_algebraMap (⟨x, ContainsSpecialLinearIsGalois h⟩ : F₀)) (fun a => IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩)
        (ind.comp (fun a => (i.castSucc, a)) (Prod.mk_right_injective _)) _ fun h => ?_
      have x0 := finsuppSupportedIUnionNe submoduleInProof_8 (pxImpl i.castSucc)
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ (hp _).2 _).2 ⟨Fin.cons c I, by
        convert h using 1
        funext a
        refine Fin.cases rfl (fun _ => rfl) a⟩
      rw [← (L.gen r K hSubmoduleBound _ (pxImpl _)).2.1] at this
      exact absurd (this.trans (n1 _ _ (detLogIdentity cVImpl (hp _).1))) (Nat.not_succ_le_self _)
    have prodEqMul : ∀ c c', co M' s c / co M' s c' ∈ K₁ := fun c c' => by
      rw [mvPolynomialSubring, mvPolynomialSubring, ← Finset.prod_div_distrib]
      refine prod_mem fun i _ => xMemK (isAlgebraicAdjoin_9 (sup_le (algebraicClosureLeMvPolynomial K₁) (Subfield.closure_le.2 ?_))
        (differentiableOnIdentity.1 g r M M' L L' d _ (pxImpl i.castSucc) _ _))
      rintro _ ⟨a, a', rfl⟩
      rw [← div_div_div_cancel_right₀ (hp i.castSucc).2]
      exact div_mem (m1 i a') (m1 i a)
    have t := pxImpl (Fin.last j)
    have tV := (hp (Fin.last j)).1
    have r1 : zilberPinkConjectureEqToL M V ≤ finrankLeMinpoly K₁ (co M' (p (Fin.last j))) :=
      (((k.hRK _ _ K₁ _ _ (finsuppSupportedIUnionNe submoduleInProof_8 t) (finsuppSupportedIUnionNe submoduleInProof_8 t)).1 c₀ (hp _).2 _).2 ⟨I, i1Impl⟩).trans
        (unfoldAlgebraicIndependentLe k.hRK (finsuppSupportedIUnionNe mb' t) (finsuppSupportedIUnionNe submoduleInProof_8 t) (isAlgebraicAlgebraMapXIdentity fun c₀ c => ⟨_, _, by rw [hι, hι]⟩))
    generalize p (Fin.last j) = T at t tV r1
    let Z := fun 𝔥 : Lie (g * j + g + (r * j + r)) => fixedFieldMemIcc (subgroupInProof_5 g r M) {T' | IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T')}
    have : ∀ 𝔥, ∃ u : Finset ℂ, F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) (Z 𝔥) →
        F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 (co M) (Subfield.closure (u : Set ℂ))) (Z 𝔥) := fun 𝔥 => by
      by_cases h : F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) (Z 𝔥)
      · exact ((G.f.subgroupInProof_21 _ _ _ _).1 _ h).1.imp fun _ x _ => x
      · exact ⟨∅, fun x => absurd x h⟩
    choose u hu using this
    have := countableLie (g * j + g + (r * j + r))
    obtain ⟨K', k1Impl, k2Impl, k3, k4⟩ := existsIntermediateFieldCountable K₁ (⋃ 𝔥, (u 𝔥 : Set ℂ)) c₁ (Set.countable_iUnion fun _ => Finset.countable_toSet _)
    obtain ⟨y1Impl, y2, -⟩ := L'.gen r K₁ a₁ T t
    obtain ⟨T', t1, t2⟩ := (G.f.binaryPolynomial _ _ _ _ _ modelInProof_6).1 _ K' y1Impl k3
    have t3Impl : T' ∈ V := detLogIdentity (closedInProof k₁ cVImpl) tV ⟨t1.1, fun f h => t1.2 f (renameRenameIsHomogeneousSubset ι hι K₁ h)⟩
    obtain ⟨z1Impl, z2Impl, -⟩ := L.gen r K' k4 T' t1.1
    have r2 : zilberPinkConjectureEqToL M V ≤ zilberPinkConjectureEqToL M (prodIdentity_3 M K' T') := by
      rw [z2Impl]
      refine r1.trans (y2.ge.trans (((G.f.submoduleMatrix_13 _ _ _ (G.f.coeffX_2 _ _ _ _ _ modelInProof_6).1).2.2.2.1 _ _ t2).trans
        ((L'.gen r K' k4 T' t1.1).2.1.le.trans (unfoldAlgebraicIndependentLe k.hRK (finsuppSupportedIUnionNe submoduleInProof_8 t1.1) (finsuppSupportedIUnionNe mb' t1.1) fun c c' =>
          isAlgebraicAdjoin_9 (sup_le_sup_right (algebraicClosureLeMvPolynomial K') _) (differentiableOnIdentity.1 g r M M' L L' d _ t1.1 c c')))))
    have eVImpl : prodIdentity_3 M K' T' = V := by_contra fun h => absurd ((n2Impl _ z1Impl).2 V hV
      ((detLogIdentity (closedInProof (k₁.trans k1Impl) cVImpl) t3Impl).ssubset_of_ne h)) (not_lt.2 r2)
    obtain ⟨𝔨, f1, f2, f3Impl⟩ := fb _ _ g r s hs T' t1.1
    have f4 := hn 𝔨 T' f1 (eVImpl.superset.trans (detLogIdentity (K := K') (by
      rw [f2]
      exact closedInProof (Subfield.closure_le.2 ((Set.subset_iUnion (fun 𝔥 => (u 𝔥 : Set ℂ)) _).trans k2Impl))
        (hu _ (by have := analyticAtEqDet r 𝔨 T' f1; rwa [f2] at this))) (xMembership _ (yMemSubmoduleSubmodule _ t1.1))))
    have boundedDegreeRename_2 : ∀ {x : Pt (g + r)}, x ∈ detEqUniv g r → boundedDegreeMembership s x ∈ detEqUniv (g * j + g) (r * j + r) := fun h =>
      ((l.lieCondition _ _ g r).1 _ _).1.2 ⟨hs, h⟩
    have L2 : matrixInProof_25 (g * j + g) M' := naturalInProof_57 (j + 1) le_rfl
    have ad := ((l.extInProof_3 _ _).2.2 _ (boundedDegreeRename_2 t)).1
    obtain ⟨-, w2Impl, submoduleExpSym⟩ := L2.mvPolynomialEqAeval_2 _ _ _ ad
    obtain ⟨π₁, π₂, e, -⟩ := (b.hB1 g r).2 (g * j) (r * j) M'
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (finsuppSupportedIUnionNe (b.extInProof_2 _ _ M' _ _ (naturalInProof_57 j (Nat.le_succ j)).good) hs)
    have submoduleInProof_20 := detLogIdentity submoduleExpSym (xMembership _ (yMemSubmoduleSubmodule _ (boundedDegreeRename_2 t))) (show boundedDegreeMembership s T' ∈ _ from ⟨boundedDegreeRename_2 t1.1, by
      rintro _ ⟨m, P, h1, h2, rfl⟩ z
      have ev : ∀ x ∈ detEqUniv g r, eval (co M' x) (bind₁ (fun i => C (co M' s (π₁ i) / co M' s c) * X (π₂ i)) P) =
          (co M' s c)⁻¹ ^ m * eval (co M' (boundedDegreeMembership s x)) P := fun x h => by
        rw [evalIdentity_8, ← mvPolynomialIdentity_2 h1]
        refine congrArg (eval · P) (funext fun i => ?_)
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, e s hs x h, smul_eq_mul]
        ring
      have := t1.2 _ ⟨_, _, h1.aeval _ fun i => isHomogeneous_C_mul_X (co M' s (π₁ i) / co M' s c) (π₂ i),
        overBind (fun a => algebraicClosureLeMvPolynomial K₁ (h2 a)) _ fun i => (overMvPolynomial_2 (prodEqMul _ _)).mul (overMvPolynomial _ _), rfl⟩
        ((ev T t).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev T' t1.1).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hc))⟩)
    have hValuationEqMax := (L2.gen _ F.AlgebraicNumbersImpl inferInstance _ (boundedDegreeRename_2 t1.1)).2.2 {boundedDegreeMembership s T'} rfl
      (Set.singleton_subset_iff.2 (aMemDetLog _ _ (boundedDegreeRename_2 t1.1)))
    have mvPolynomialEval := Nat.sInf_le (s := {m | ∃ S, FinModelModelPData M' S ∧ {boundedDegreeMembership s T'} ⊆ S ∧ zilberPinkConjectureEqToL M' S = m}) (m := sd (boundedDegreeMembership s T))
      ⟨_, ⟨_, _, ad, botBound l _, rfl⟩, Set.singleton_subset_iff.2 submoduleInProof_20, w2Impl⟩
    rw [differentiableOnGtEval, F.defect, sub_left_inj, Nat.cast_inj] at hValuationEqMax
    rw [hValuationEqMax, f3Impl] at mvPolynomialEval
    rw [Nat.succ_mul]
    exact (Nat.add_le_add i0 f4).trans mvPolynomialEval

end OptimalSubvarieties.matrixInProof_45.SubmoduleCondition
