import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt3

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45.submoduleInProof_90
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial OptimalSubvarieties.C
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} {𝔥 : Lie (g + r)} {T : Pt (g + r)}

theorem existsIntermediateFieldCountable (K : Subfield ℂ) (t : Set ℂ) (hK : Countable K) (ht : t.Countable) :
    ∃ L : Subfield ℂ, K ≤ L ∧ t ⊆ L ∧ Countable L ∧ IsAlgClosed L := by
  have : Countable (Subfield.closure (K ∪ t : Set ℂ)) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.union hK ht).le_aleph0 le_rfl))
  have s : (K ∪ t : Set ℂ) ⊆ (algebraicClosure (Subfield.closure (K ∪ t : Set ℂ)) ℂ).toSubfield := fun x h =>
    IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure h⟩ : Subfield.closure (K ∪ t : Set ℂ))
  exact ⟨_, fun x h => s (.inl h), fun x h => s (.inr h), ((Algebraic.countable (Subfield.closure (K ∪ t : Set ℂ)) ℂ).mono
    fun _ h => mem_algebraicClosure_iff.1 h).to_subtype, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed⟩

variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b1Impl : B1Impl) (b : OffMonoBaseVarTData g r M 𝒯) (a : SubSubmoduleCondition 𝔥 T)
include l a in
theorem factorialBound : ∃ 𝔮, IntegralIdentityLogCondition 𝔮 T ∧ 𝔥 ≤ 𝔮 ∧ 𝔮 ≤ 𝔥.normalizer :=
  let ⟨_, hp, h⟩ := (l.extInProof_3 g r).2.1
  ⟨_, (h T a.1).1.normalizerInProof l a, le_inf (fun A m => (hp A).2 (a.2.1 A m)) 𝔥.le_normalizer, inf_le_right⟩
include G l a in
theorem qMemSubgroup : ∀ q ∈ detEqUniv g r, q ∈ closure (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) → q ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T) := by
  intro q hq cl
  obtain ⟨𝔮, q1Impl, q2Impl, q3Impl⟩ := factorialBound l a
  obtain ⟨m1, prodEqMul, -, modelInProof⟩ := l.lieCondition g r g r
  obtain ⟨𝔨, hLie_7⟩ := modelInProof 𝔮 𝔥 𝔮 q1Impl.2.1 q2Impl q3Impl le_rfl
  have boundedDegreeRename_2 : ∀ {s y : Pt (g + r)}, s ∈ detEqUniv g r → y ∈ detEqUniv g r → boundedDegreeMembership s y ∈ detEqUniv (g + g) (r + r) := fun u v => (m1 _ _).1.2 ⟨u, v⟩
  have a₂ := (hLie_7 _).2 ⟨T, T, rfl, q1Impl, q1Impl, yMemSubmoduleSubmodule _ a.1⟩
  let Γ : Subgroup (submoduleAddSubmonoid ((g + g) + (r + r))) :=
    { carrier := {δ | baseVarInProof δ ∧ ∃ γ ∈ subgroupInProof_5 g r M, ∀ s ∈ detEqUniv g r, ∀ y ∈ detEqUniv g r, arithmeticActionImpl δ.1 (boundedDegreeMembership s y) = boundedDegreeMembership s (arithmeticActionImpl γ.1 y)}
      mul_mem' := fun ⟨u, γ, v, w⟩ ⟨u', γ', v', w'⟩ => ⟨baseVarInProof_5 l u u', γ * γ', mul_mem v v', fun s hs y hy => by
        rw [arithmeticActionIdentity G l u' u (boundedDegreeRename_2 hs hy), w' s hs y hy, w s hs _ (arithmeticActionMembership G l (baseVarInProof_2 l v') hy),
          arithmeticActionIdentity G l (baseVarInProof_2 l v') (baseVarInProof_2 l v) hy]⟩
      one_mem' := ⟨fun _ => one_mulVec _, 1, one_mem _, fun s _ y _ => by rw [arithmeticActionEqEval, arithmeticActionEqEval]⟩
      inv_mem' := fun ⟨u, γ, v, w⟩ => ⟨baseVarInProof_3 l u, γ⁻¹, inv_mem v, fun s hs y hy => by
        have i := baseVarInProof_2 l (inv_mem v)
        have := arithmeticActionIdentity_2 G l u (boundedDegreeRename_2 hs (arithmeticActionMembership G l i hy))
        rwa [w s hs _ (arithmeticActionMembership G l i hy), ← arithmeticActionIdentity G l i (baseVarInProof_2 l v) hy, mul_inv_cancel, arithmeticActionEqEval] at this⟩ }
  obtain ⟨δ, ⟨-, γ, v, w⟩, X, hX, e⟩ := (l.conjInProof_2 _ _).2.2 Γ 𝔨 _ (fun _ h => h.1) a₂ _ (boundedDegreeRename_2 a.1 hq) (map_mem_closure (f := boundedDegreeMembership T)
    ((Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const continuous_id).matrix_reindex _ _) cl (by
      rintro _ ⟨γ, v, y, hy, rfl⟩
      obtain ⟨δ, u, -, w⟩ := prodEqMul 1 γ (fun _ => one_mulVec _) (baseVarInProof_2 l v)
      simp only [arithmeticActionEqEval] at w
      exact ⟨δ, ⟨u, γ, v, w⟩, _, a₂.submoduleSubmoduleIff.2 ((hLie_7 _).2 ⟨T, y, rfl, q1Impl, q1Impl.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion q2Impl T hy), hy⟩), (w T a.1 y hy.1).symm⟩))
  obtain ⟨s, y, rfl, a1, a2, a3⟩ := (hLie_7 X).1 (a₂.submoduleSubmoduleIff.1 hX)
  obtain ⟨rfl, -, -, e⟩ := fromBlocks_inj.1 ((reindex _ _).injective (e.trans (w s a1.1 y a2.1)))
  exact ⟨γ, v, y, a3, e⟩

include G l k b1Impl b a
theorem gen (K : Subfield ℂ) [Countable K] :
    ∃ x ∈ submoduleSubmodule 𝔥 T, minpolyIdentity 𝔥 T ≤ finrankLeMinpoly K (co M x) ∧ submoduleSubmodule 𝔥 T ⊆ F.detLog (detEqUniv g r) (co M) K x := by
  obtain ⟨D, Φ, Ξ, h⟩ := l.conjInProof_9 g r 𝔥 T a
  obtain ⟨op, comapIffValuation, z, -, im⟩ := h.op
  have analyticAtGtPolynomial : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analyticAtGtMvPolynomial_2 (analyticAtGtMatrix b1Impl (fun i j => h.analyticAtGtPolynomial i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (elimAddCases g r M) K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.conjInProof_30 _ D (Set.range fun Q w => eval (co M (Φ w)) (map K.subtype Q)) op
    (comapIffValuation.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact analyticAtGtPolynomial _)
  have m₀ : Φ w₀ ∈ submoduleSubmodule 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : submoduleSubmodule 𝔥 T ⊆ F.detLog (detEqUniv g r) (co M) K (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := specIff.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := finsuppSupportedIUnionNe b m₀.1
  refine ⟨_, m₀, ?_, sub⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (finsuppSupportedIUnionNe b a.1)
    obtain ⟨Ψ, ρ, ackBound_4, -, d, inj, mem⟩ := existsDifferentiableOnMetric l b1Impl b a hc rfl
    obtain ⟨j, hj⟩ := G.f.conjInProof_39 _ _ Ψ ρ ackBound_4 d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c₀ (evalEqZero_42 (sub (yMemSubmoduleSubmodule _ a.1)) hc).1 _).2
      ⟨j, aEqZero_3.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact evalEqZero_38 (sub hy.1) hy.2 j o e

theorem inlMemCone (K : Subfield ℂ) [Countable K] (r1 : ∀ x ∈ submoduleSubmodule 𝔥 T, finrankLeMinpoly K (co M x) ≤ minpolyIdentity 𝔥 T) (x : elimAddCases g r M → ℂ) (o : subalgebraMvPolynomial 𝒯 x)
    (hx : ∀ n (P : MvPolynomial (elimAddCases g r M) ℂ), P.IsHomogeneous n → (∀ y ∈ submoduleSubmodule 𝔥 T, eval (co M y) P = 0) → eval x P = 0) :
    ∃ y ∈ submoduleSubmodule 𝔥 T, IdealIndRenameBindData (co M y) x := by
  classical
  obtain ⟨⟨U, hU, xU⟩, sigInProof⟩ := o
  obtain ⟨x₀, m₀, -, sub⟩ := gen G l k b1Impl b a K
  have x0 := finsuppSupportedIUnionNe b m₀.1
  obtain ⟨D, Φ, Ξ, h⟩ := l.conjInProof_9 g r 𝔥 T a
  obtain ⟨op, comapIffValuation, z, -, im⟩ := h.op
  have analyticAtGtPolynomial : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analyticAtGtMvPolynomial_2 (analyticAtGtMatrix b1Impl (fun i j => h.analyticAtGtPolynomial i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  choose cc hcc using sigInProof
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.totalDegreeEqAeval (co M) c₀ '' {y ∈ submoduleSubmodule 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ submoduleSubmodule 𝔥 T, co M y c₀ ≠ 0 → eval (F.totalDegreeEqAeval (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have isHomogeneousDvdCastRingHom : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, q1Impl, q2Impl⟩ := evalIdentity_114 P c₀
    (q2Impl x).1 (hx n Q q1Impl fun y a => (q2Impl _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using isHomogeneousDvdCastRingHom 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := evalIdentity_114 P c₀
    obtain ⟨n', Q', -, q'⟩ := evalIdentity_114 P' c₀
    refine ((G.f.conjInProof_35 _ D _ op comapIffValuation (analyticAtGtPolynomial Q).differentiableOn).2 _ (analyticAtGtPolynomial Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : elimAddCases g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.conjInProof_12 _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (minpolyIdentity 𝔥 T) A pr rfl
    (rNeAeval pr fun j => by
      by_contra! n
      have c0 : co M x₀ c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((evalEqZero_42 (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ c0 _).2 ⟨j, aEqZero_3.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.totalDegreeEqAeval (co M) c₀ y) P).trans (evalEqZero_38 (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, subgroupInProof_7⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, s3Impl⟩ := b.proper K subgroupInProof_7 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := s3Impl p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, mvPolynomialSubring⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (arithmeticActionIdentity_2 G l (baseVarInProof_2 l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.totalDegreeEqAeval, invNeZeroDivEqInvMul_2 ⟨s, s0, mvPolynomialSubring⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun mvPolynomialSubring c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have algebraMapIdentity_3 := fun i => (continuousOnGt_3 b1Impl M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (algebraMapIdentity_3 i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (algebraMapIdentity_3 c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => finsuppSupportedIUnionNe b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := qMemSubgroup G l a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, mvPolynomialSubring⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun mvPolynomialSubring c₀ ▸ q0)⟩, funext fun i => by
        rw [F.totalDegreeEqAeval, ← invNeZeroDivEqInvMul_2 ⟨s, s0, mvPolynomialSubring⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := (l.extInProof_12 g r 𝔥 T a).2.1 y hy.1
      have := existsDifferentiableOnMetric l b1Impl b n1 hy.2 toNNRealSubmodule
      rwa [n2Impl] at this)
    _ isHomogeneousDvdCastRingHom ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]


theorem uNeFinrank (gc : MvPolynomialCondition) (hg : ValuationCondition g M c 𝒯) {𝔮 lieInProof_139 : Lie (g + r)} {𝔲 subInProof_23 : Sub r} {a' : Pt (g + r)} (sl : LieSubNormalizerClsData 𝔮 𝔥 lieInProof_139 subInProof_23)
    (u : detNeAlgebraMap g 𝔲 ≤ 𝔥) (q : IntegralIdentityLogCondition 𝔮 T) (w : a' ∈ submoduleSubmodule 𝔥 T) (q' : IntegralIdentityLogCondition lieInProof_139 a') {𝒬 : Finset (MvPolynomial (elimAddCases g r M × elimAddCases g r M) ℂ)}
    (h1 : ∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgebraicNumbersImpl) ∧ ∃ n, P.IsHomogeneous n)
    (h2 : ∀ p ∈ detEqUniv g r, ∀ p' ∈ detEqUniv g r, (∀ P ∈ 𝒬, eval (fun i => co M p i.1 * co M p' i.2) P = 0) ↔
      ∃ γ ∈ subgroupInProof_5 g r M, ∃ γ' ∈ subgroupInProof_5 g r M, IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 p) ∧ IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl γ'.1 p') ∧ arithmeticActionImpl γ'.1 p' ∈ submoduleSubmodule 𝔥 (arithmeticActionImpl γ.1 p)) :
    ∀ x ∈ submoduleSubmodule 𝔥 T, finrankLeMinpoly (detIdentity_2 F.AlgebraicNumbersImpl (co M a')) (co M x) ≤ minpolyIdentity 𝔥 T := by
  intro x hx
  have x0 := finsuppSupportedIUnionNe b hx.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have toXInProof := countableDetIdentity F.AlgebraicNumbersImpl (co M a')
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (detIdentity_2 F.AlgebraicNumbersImpl (co M a')) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  refine k.conjInProof_38 _ _ _ ((fun δ : submoduleAddSubmonoid (g + r) => (fun y i => co M y (j i) / co M y c₀) ''
    {y ∈ submoduleSubmodule 𝔥 (arithmeticActionImpl δ.1 a') | co M y c₀ ≠ 0}) '' {δ | IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl δ.1 a')}) toXInProof ((Set.to_countable _).image _) ?_ fun t ht => ?_
  · rintro _ ⟨δ, (z : IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl δ.1 a')), rfl⟩
    have z1Impl := z.up sl.le.2.2.1 q.2.1
    obtain ⟨D, Φ, Ξ, h⟩ := l.conjInProof_9 g r 𝔥 _ ((((l.extInProof_3 g r).2.2 _ z.1).2.2.2.1 𝔥 a.2.1).2 ((z1Impl.subDepLeU l).trans sl.le.2.1))
    have im := h.op.2.2.2.2
    have e1 := (l.conjInProof_7 g r 𝔮 𝔥 lieInProof_139 𝔲 subInProof_23 _ _ sl u z1Impl (yMemSubmoduleSubmodule _ z.1) z).2.1
    have e2 := (l.conjInProof_7 g r 𝔮 𝔥 lieInProof_139 𝔲 subInProof_23 _ _ sl u q w q').2.1
    have e3Impl := q.minpolyIdentityIdentity l z1Impl
    have e4 := q'.minpolyIdentityIdentity l z
    refine ⟨minpolyIdentity 𝔥 (arithmeticActionImpl δ.1 a'), by omega, {w ∈ D | co M (Φ w) c₀ ≠ 0}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (analyticAtGtMatrix b1Impl (fun a b => h.analyticAtGtPolynomial a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _).div
        (analyticAtGtMatrix b1Impl (fun a b => h.analyticAtGtPolynomial a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _) hw.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := im.ge hy.1
      exact ⟨w, ⟨hw, hy.2⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, ⟨im.le ⟨w, hw.1, rfl⟩, hw.2⟩, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.coeffX_4 _ toXInProof).1 _ _ t hj ht
    have algebraMapIdentity_5 : ∀ t ∈ F.AlgebraicNumbersImpl, σ t = t := fun t h => fx t ((le_sup_left : F.AlgebraicNumbersImpl ≤ _) h)
    obtain ⟨p, -, -, -, hp, par⟩ := gc g r M hg.maxIdentity.1 hg.overSpec σ (algebraMapIdentity_5 _ (powMemAlgebraicNumbers hg.maxIdentity.1)) x hx.1
    obtain ⟨γ, hγ, δ, -, a1, a2, a3⟩ := (h2 p hp a' w.1).1 fun P m => by
      have := congrArg σ ((h2 x hx.1 a' w.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simp only [arithmeticActionEqEval]
        exact ⟨q.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion sl.le.1 T hx), q', ((l.extInProof_12 g r 𝔥 T a).2.1 x hx).2.1.ge w⟩⟩ P m)
      obtain ⟨n, hP⟩ := (h1 P m).2
      obtain ⟨s, -, e⟩ := par
      obtain ⟨s', -, e'⟩ := invNeZeroSmulSmul (neIffReplaceGt (finsuppSupportedIUnionNe b w.1) fx)
      have z : eval (fun i : elimAddCases g r M × elimAddCases g r M => σ (co M x i.1) * σ (co M a' i.2)) P = 0 := by
        simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, algebraMapIdentity_5 _ ((h1 P m).1 _)] at this ⊢
        exact this
      rw [← mul_eq_zero_of_right ((s * s') ^ n) z, ← mvPolynomialIdentity_2 hP]
      exact congrArg (eval · P) (funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans
        (mul_mul_mul_comm _ _ _ _))
    have pr := mulNeZeroSmulSmul par (((b.mem γ).1 hγ).2 p hp)
    refine ⟨_, ⟨δ, a2, rfl⟩, arithmeticActionImpl γ.1 p, ⟨⟨a1.1, by simpa using neg_mem a3.2⟩, ?_⟩, funext fun i => by
      rw [← hσ, map_div₀]; exact invNeZeroDivEqInvMul_2 pr _ _⟩
    obtain ⟨s, s0, e⟩ := pr
    rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)

end OptimalSubvarieties.matrixInProof_45.submoduleInProof_90
