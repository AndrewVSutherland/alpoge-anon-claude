import P.MixedShimuraVarieties.JacobiForms.MaxLeRange

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}

theorem mapFinsuppProdMapPow (D : distLeAdd g r M 𝔲) {σ : ℂ ≃+* ℂ} {p p' : Pt (g + r)} (h : F.ClosedConditionDimCondition_2 (detEqUniv g r) (co M) σ p p') :
    F.ClosedConditionDimCondition_2 (detEqUniv g r) D.θ σ p p' := by
  obtain ⟨N, hN⟩ := degreeEqN D
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show (fun i => σ (D.θ p i)) = optionEquivLeftEqZero D.α fun i => σ (co M p i) from funext fun i => by
    simp only [distLeAdd.θ, optionEquivLeftEqZero, map_finsuppProd, map_pow]]
  exact powNeZeroDegreeIdentity hN h.2.2
theorem existsSubmoduleSubmodule_3 (cl : IsDomainHenselianLocalRingCondition) {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c 𝒯) {𝔥 : Lie (g + r)} {T : Pt (g + r)}
    (a : IntegralIdentityLogCondition 𝔥 T) {x : elimAddCases g r M → ℂ} (o : subalgebraMvPolynomial 𝒯 x) (h : ∀ n P, P.IsHomogeneous n → Over F.AlgebraicNumbersImpl P →
      (∀ y ∈ submoduleSubmodule 𝔥 T, eval (co M y) P = 0) → eval x P = 0) : ∃ y ∈ submoduleSubmodule 𝔥 T, IdealIndRenameBindData (co M y) x := by
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔥 T a
  refine im x o fun n P hP z => ?_
  have := d n P hP z
  clear hP z
  induction this using Submodule.span_induction with
  | mem Q q => exact h n Q q.1 q.2.1 q.2.2
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
  | smul t _ _ a => rw [smul_eval, a, mul_zero]

variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame)
include G l
theorem equivMulRight {V W : Set (Pt (g + r))} (h : W ⊆ detEqUniv g r) (s : V ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) W) :
    fixedFieldMemIcc (subgroupInProof_5 g r M) V ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) W := by
  rintro _ ⟨γ, a, x, b, rfl⟩
  obtain ⟨δ, c, y, d, rfl⟩ := s b
  exact ⟨γ * δ, mul_mem a c, y, d, (arithmeticActionIdentity G l (baseVarInProof_2 l c) (baseVarInProof_2 l a) (h d)).symm⟩
theorem existsSubmoduleSubmodule {𝔥 : Lie (g + r)} {T p : Pt (g + r)} (a : IntegralIdentityLogCondition 𝔥 T) (h : p ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) :
    ∃ lieInProof_140, (IntegralIdentityLogCondition lieInProof_140 p ∧ submoduleSubmodule lieInProof_140 p ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) ∧ ∀ 𝔲, detNeAlgebraMap g 𝔲 ≤ 𝔥 → detNeAlgebraMap g 𝔲 ≤ lieInProof_140 := by
  obtain ⟨γ, hγ, x, hx, rfl⟩ := h
  obtain ⟨lieInProof_140, c⟩ := existsDerivation G γ 𝔥
  obtain ⟨-, u, t⟩ := traceDivisibility G l (baseVarInProof_2 l hγ) c
  refine ⟨lieInProof_140, ⟨(t x hx.1).2.1 (a.submoduleSubmoduleIff.1 hx), ?_⟩, u⟩
  rw [← (t x hx.1).2.2.1, a.matrixIdentity_28 (a.submoduleSubmoduleIff.1 hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨γ, hγ, y, hy, rfl⟩

theorem monoGood (b1Impl : B1Impl) (good : SubMembershipValuationCondition) (submoduleInProof_8 : MBImpl) (cjImpl : SubIsSymmCondition) (gc : MvPolynomialCondition) (commuteRefl : ValuationConditionLieCondition) (cl : IsDomainHenselianLocalRingCondition) (fderivGt : SubringMonomialIsOfFinAdCondition) : SubringSpecCondition := by
  refine fun g => PrimesPminLogPminData.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := submoduleInProof_8 g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := fderivGt g r M c 𝒯 hg 𝔲 D
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := q F.AlgebraicNumbersImpl
  have key : ∀ 𝔥 T, IntegralIdentityLogCondition 𝔥 T → detNeAlgebraMap g 𝔲 ≤ 𝔥 → F.Subvariety (detEqUniv g r) D.isHomogeneousIdentity (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) ∧
      F.dim (detEqUniv g r) D.isHomogeneousIdentity (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) + Module.finrank ℚ 𝔲 = minpolyIdentity 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T) = F.detLog (detEqUniv g r) (co M) F.AlgebraicNumbersImpl x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨arithmeticActionMembership G l (baseVarInProof_2 l hγ) hy.1, fun f m z =>
          (evalIff_2 m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := existsSubmoduleSubmodule_3 cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T), submoduleSubmodule (detNeAlgebraMap g 𝔲) y ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := existsSubmoduleSubmodule G l a hy
      (submoduleSubmoduleInclusion (h' 𝔲 u) y).trans h.2
    have e2 : fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T) = D.detLog F.AlgebraicNumbersImpl x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (q1Impl m)⟩)
      (detLogIdentity ((q2Impl _).2 ⟨e1 ▸ xMemDetLog _ _ _ _, st⟩) (xMembership _ hx))
    rw [← e, (q3Impl x hx.1).2.2.2 (e1 ▸ st x (xMembership _ hx)), e2, (q3Impl x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.binaryPolynomial _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have auImpl := fun T h => ((l.extInProof_3 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (auImpl p hp).1, le_sup_right, rfl⟩, xMembership _ (yMemSubmoduleSubmodule _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := aMembership_18 G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((auImpl T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => xMembership _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact arithmeticActionMembership G l (baseVarInProof_2 l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, algebraicNumbers_11 G b1Impl hg b commuteRefl D fun y hy => (existsSubmoduleSubmodule G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨lieInProof_140, h, h'⟩ := existsSubmoduleSubmodule G l a m
    exact equivMulRight G l (fun _ h => h.1) ((submoduleSubmoduleInclusion (sup_le (h.1.subDepLeU l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.maxIdentity.1 hg.overSpec σ hσ p hp
    exact ⟨p', mapFinsuppProdMapPow D co, Nat.add_right_cancel ((key _ p' (auImpl p' mk.tgt).1 le_sup_right).2.trans
      ((cjImpl g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (auImpl p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, subringInProof_503⟩ := (l.conjInProof_2 g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : submoduleAddSubmonoid (g + r)) 𝔥 => fixedFieldMemIcc (subgroupInProof_5 g r M) (arithmeticActionImpl γ⁻¹.1 '' {x | IntegralIdentityLogCondition 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.extInProof_8 g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨lieInProof_140, cjImpl⟩ := existsDerivation G γ 𝔥
    obtain ⟨t1, -, t⟩ := traceDivisibility G l hγ cjImpl
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, lieInProof_140, (subringInProof_503 _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | IntegralIdentityLogCondition lieInProof_140 x} = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.submoduleSubmoduleIff.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ submoduleSubmodule 𝔥 T) => (arithmeticActionIdentity G l hγ (baseVarInProof_3 l i) h.1).symm]
    refine Set.Subset.antisymm (equivMulRight G l (fun _ h => h.1) ?_) (equivMulRight G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (arithmeticActionIdentity_2 G l (baseVarInProof_2 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, arithmeticActionMembership G l (baseVarInProof_2 l m) hy.1]

theorem monoDepGt_10 (b1Impl : B1Impl) (good : SubMembershipValuationCondition) (submoduleInProof_8 : MBImpl) (gc : MvPolynomialCondition) (cl : IsDomainHenselianLocalRingCondition) : MvPolynomialSubgroupCondition_8 := by
  refine fun g => PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (good g) (good (g + g))) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, hBaseInProof_4, hg₂⟩ r 𝔮 𝔟 lieInProof_139 subInProof_23 a a' sl ha hw ha'
  have b := submoduleInProof_8 g r M c 𝒯 hg
  obtain ⟨𝔥, hLowIff⟩ := (l.lieCondition g r g r).2.2.2 𝔮 𝔟 lieInProof_139 ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (hLowIff _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, injectiveIdentity⟩ := (b1Impl g r).2 g r M
  let 𝒜 : Set (MvPolynomial (elimAddCases g r M × elimAddCases g r M) ℂ) := {P | (Over F.AlgebraicNumbersImpl P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, IntegralIdentityLogCondition 𝔮 x → IntegralIdentityLogCondition lieInProof_139 y → y ∈ submoduleSubmodule 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : elimAddCases g r M → ℂ}, IdealIndRenameBindData x x' → IdealIndRenameBindData y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← mvPolynomialIdentity_2 hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ detEqUniv g r, ∀ p' ∈ detEqUniv g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ subgroupInProof_5 g r M, ∃ γ' ∈ subgroupInProof_5 g r M, IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 p) ∧ IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl γ'.1 p') ∧
        arithmeticActionImpl γ'.1 p' ∈ submoduleSubmodule 𝔟 (arithmeticActionImpl γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := existsSubmoduleSubmodule_3 cl hg₂ a₂ ((submoduleInProof_8 _ _ M c₂ hBaseInProof_4 hg₂).off _ (((l.lieCondition g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨overMvPolynomial_3 o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.submoduleSubmoduleIff.2 ((hLowIff _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (hLowIff z).1 (a₂.submoduleSubmoduleIff.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := injectiveIdentity k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (invNeZeroSmulSmul ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', e3Impl⟩ := b.sep p' hp' y a2.1 (invNeZeroSmulSmul ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, e3Impl ▸ a2, e2 ▸ e3Impl ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.coeffX_4 _ (countableDetIdentity _ _)).2.1 _ ((Set.countable_iUnion (ι := submoduleAddSubmonoid (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl δ.1 a) ∧ y ∈ submoduleSubmodule 𝔟 (arithmeticActionImpl δ.1 a) ∧ IntegralIdentityLogCondition lieInProof_139 y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact invNeZeroDivEqInvMul_2 ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (xMembership _
        ((l.conjInProof_7 g r 𝔮 𝔟 lieInProof_139 𝔲 subInProof_23 _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.submoduleSubmoduleIff.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have algebraMapIdentity_5 : ∀ t ∈ F.AlgebraicNumbersImpl, σ t = t := fun t h => fx t ((le_sup_left : F.AlgebraicNumbersImpl ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.maxIdentity.1 hg.overSpec σ (algebraMapIdentity_5 _ (powMemAlgebraicNumbers hg.maxIdentity.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.maxIdentity.1 hg.overSpec σ (algebraMapIdentity_5 _ (powMemAlgebraicNumbers hg.maxIdentity.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, algebraMapIdentity_5 _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (mulNeZeroSmulSmul (mulNeZeroSmulSmul (neIffReplaceGt (D.evalIffFilter ha.1) fx)
      (mapFinsuppProdMapPow D c1).2.2) (D.coeffMembershipIdentity_2 G l hγ c1.2.1))
    have i1Impl := baseVarInProof_2 l hδ
    have w := submoduleSubmoduleInclusion u _ (((traceDivisibility G l i1Impl ((l.extInProof_20 g r _ ((l.extInProof_10 g r).2.2.1 δ i1Impl).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨arithmeticActionMembership G l i1Impl ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (integralBoundBound_2 sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact invNeZeroDivEqInvMul_2 (mulNeZeroSmulSmul (mapFinsuppProdMapPow D₁ c2).2.2 (D₁.coeffMembershipIdentity_2 G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (invNeZeroSmulSmul (((b.mem γ).1 hγ).2 p hp)) (invNeZeroSmulSmul (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end OptimalSubvarieties.C
