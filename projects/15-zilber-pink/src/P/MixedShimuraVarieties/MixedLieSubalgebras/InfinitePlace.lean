import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing
import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt3
import P.MixedShimuraVarieties.MixedLieSubalgebras.LinearCombinationSingleLinearCombination
import P.MixedShimuraVarieties.MixedLieSubalgebras.ReplaceThreePos
import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt2
import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt
import P.MixedShimuraVarieties.MixedLieSubalgebras.OnePosElimIff

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame)
include G l
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_25 {infinitePlaceInProof : ℕ} (b1Impl : B1Impl) (good : InfinitePlaceValuationCondition infinitePlaceInProof) (submoduleInProof_8 : MBImpl) (cjImpl : SubIsSymmCondition) (gc : MvPolynomialCondition) (commuteRefl : ValuationConditionLieCondition) (cl : IsDomainHenselianLocalRingCondition) (fderivGt : SubringMonomialIsOfFinAdCondition) : InfinitePlaceSpecCondition infinitePlaceInProof := by
  refine fun g => SubringSubCondition_4.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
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

end OptimalSubvarieties.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame)
include G l
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_19 {infinitePlaceInProof : ℕ} (b1Impl : B1Impl) (good : InfinitePlaceValuationCondition infinitePlaceInProof) (submoduleInProof_8 : MBImpl) (gc : MvPolynomialCondition) (cl : IsDomainHenselianLocalRingCondition) : InfinitePlaceLieCondition_2 (infinitePlaceInProof + 1) := by
  refine fun g => SubringSubCondition_4.mono (SubringSubCondition_4.depGt (good g).up (good (g + g)).adjoinIdentity_2) ?_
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
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_21 {infinitePlaceInProof : ℕ} (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b1Impl : B1Impl) (good : InfinitePlaceValuationCondition infinitePlaceInProof) (submoduleInProof_8 : MBImpl) (cl : IsDomainHenselianLocalRingCondition) : InfinitePlaceSubCondition infinitePlaceInProof := by
  refine fun g => SubringSubCondition_4.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 subIsSymm => ?_
  classical
  have b := submoduleInProof_8 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := aMembership_18 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (Ox r → ℤ) →ₗ[ℤ] (subgroupEquiv 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ subgroupEquiv 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (elimAddCases g r M →₀ ℕ) := {β | ∀ v ∈ subgroupEquiv 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (Ox r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [singleEqInr, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have inlInr_2 : 0 < Fintype.card (Ox r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (Ox r) * (K + 1) = N at dA inlInr_2
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, ixImpl⟩ : ∃ α : Fin n → elimAddCases g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', DegreeSumCondition 𝔲 (α i) (α i') := fun i i' => elimIff_4.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : Ox r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => ixImpl (inrGtEqMatrix c fun _ => K + 1) fun v _ => by rw [sumIdentity_96, dIdentity_2]
  choose ι hι using fun c (k : elimAddCases g r M) => ixImpl (inrGtEqMatrix c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [sumIdentity_96, map_add, dIdentity_2, finsuppEqSingle_2, up]
  choose matrixInProof hp using fun c i => ixImpl (inrGtEqMatrix c (valuationLePow (α i))) fun v h => by rw [← hα i v h, sumIdentity_96, dIdentity_2, sumIdentity_96]
  have starRingEndEqNorm : ∀ c β, β + degree β • α (i₀ c) = inrGtEqMatrix c (valuationLePow β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, finsuppEqSingle_2, singleEqFinsupp]
      conv_lhs => rw [← up k.1]
      simp only [map_add, singleEqFinsupp, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (Ox r → ℤ)), ∃ (m : ℕ) (d : Ox r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ inrGtEqMatrix c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (Ox r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : Ox r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ inrGtEqMatrix c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := ixImpl (inrGtEqMatrix c fun o => (K + 1 + a o).toNat) fun v hvImpl => by
        rw [sumIdentity_96, dIdentity_2, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v hvImpl, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h1Impl, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h1Impl]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have evalIdentityNeZero_4 : ∀ {x : elimAddCases g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, finsuppAntidiagIffDegree x (inrGtEqMatrix c d) ≠ 0 := fun h d => by
    rw [prodIdentity_16]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ detEqUniv g r, ∀ s : Finset (elimAddCases g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, DegreeSumCondition 𝔲 β β') →
      ∃ (γ : elimAddCases g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : Ox r → ℕ), ∀ o, valuationLePow β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (valuationLePow β₀), fun o => _ - valuationLePow β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (inrGtEqMatrix c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (valuationLePow β o : ℤ) - valuationLePow β₀ o) ((hφ _).2 fun v hvImpl => by
        have := elimIff_4.1 (hs β hβ β₀ hβ₀) v hvImpl
        rw [sumIdentity_96, sumIdentity_96, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : inrGtEqMatrix c (valuationLePow β) + inrGtEqMatrix c d₀ + m • α (i₀ c) = inrGtEqMatrix c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + inrGtEqMatrix c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = inrGtEqMatrix c (valuationLePow β) + inrGtEqMatrix c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [starRingEndEqNorm]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨inrGtEqMatrix c d₀ + m • α (i₀ c), degree z₀, supportIff_2.1 (by
      rw [addEqMul_7, powIdentity_60, h₀]; exact mul_ne_zero (evalIdentityNeZero_4 hc _) (pow_ne_zero _ (evalIdentityNeZero_4 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right inlInr_2 ?_)
    rw [← degreeIdentity_6 dg, ← degreeIdentity_6 dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : Ox r → toLexInProof g M, ∀ i, (∀ x : elimAddCases g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → finsuppAntidiagIffDegree x (α i) ≠ 0) → i ∈ V, subIsSymm,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, elimInrGt⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, ackBound_4, hρ⟩ => ?_, ?_⟩,
    fun π i => ixImpl _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact evalIdentityNeZero_4 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => finsuppAntidiagIffDegree (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 elimInrGt i (hc i h)
    have powEqHasAntidiagonal : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → finsuppAntidiagIffDegree y z = finsuppAntidiagIffDegree y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right inlInr_2 (by rw [← degreeIdentity_6 dg, ← degreeIdentity_6 dg, e])))) fun T _ => by
          rw [map_sub, evalEqMul, evalEqMul, linearCombinationIdentity, linearCombinationIdentity, e, sub_self]
      rwa [map_sub, evalEqMul, evalEqMul, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, vAddRingChar⟩ := existsSubmoduleSpan (Set.range fun o i => (valuationLePow (α i) o : ℚ)) (fun i => y (matrixInProof c i))
      (fun i => hc _ fun x _ h => hp c i ▸ evalIdentityNeZero_4 h _) fun p q h => by
        have := powEqHasAntidiagonal (∑ i, Finsupp.single (matrixInProof c i) (p i)) (∑ i, Finsupp.single (matrixInProof c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (inrGtEqMatrix c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (valuationLePow (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [sumEqProd_2, finsuppEqPow_2] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have y0Impl : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ evalIdentityNeZero_4 h _
    have y1Impl : ∀ k, (∀ x : elimAddCases g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (valueNeZero _) (hc _ fun x a a' => by
      rw [hι, addEqMul_7, finsuppEqPow_2, pow_one]; exact mul_ne_zero (evalIdentityNeZero_4 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      y1Impl _ fun x a _ => a u h⟩, fun o => ⟨c o, y1Impl _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, evalIdentity_8]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change finsuppAntidiagIffDegree _ _ = 0
              rw [h₀, prodIdentity_16]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := evalIff (M := M) l b1Impl hT fun o => mul_ne_zero (valueNeZero (τ o))
              (evalIdentityNeZero_4 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← mvPolynomialIdentity_2 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change finsuppAntidiagIffDegree _ _ = _; rw [hι, addEqMul_7, finsuppEqPow_2, pow_one])
        rw [map_mul, eval_X, evalIdentity_8] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left y0Impl
    refine ⟨T, hT, mulNeZeroSmulSmul (powNeZeroDegreeIdentity dg par) (invNeZeroSmulSmul ⟨y (i₀ c) ^ N, pow_ne_zero _ y0Impl, funext fun i => ?_⟩)⟩
    have := powEqHasAntidiagonal (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (matrixInProof c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← starRingEndEqNorm, dg])
    simp only [addEqMul_7, finsuppEqPow_2, pow_one, mapDomainIdentity] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, vAddRingChar]
    refine (mulIdentity_147 _ _ _).trans ?_
    rw [finsuppInductionLinearGt, sumIdentity_96]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', DegreeSumCondition 𝔲 β β' → finsuppAntidiagIffDegree (co M T') β * finsuppAntidiagIffDegree (co M T) β' = finsuppAntidiagIffDegree (co M T') β' * finsuppAntidiagIffDegree (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := aevalIdentity_36 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, optionEquivLeftEqZero α (co M T') (j i) = ρ ^ e * ∏ i, optionEquivLeftEqZero α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (finsuppAntidiagIffDegree (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (elimIffSumIdentity (by simp))
    obtain ⟨w, hw, vAddRingChar⟩ := existsSubmoduleSpan (subgroupEquiv 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← prodIdentity_16]
        rw [div_eq_div_iff (evalIdentityNeZero_4 hc _) (evalIdentityNeZero_4 hc _)]
        exact cr _ _ (elimIff_4.2 fun v hvImpl => by rw [sumIdentity_96, sumIdentity_96, dIdentity_2, dIdentity_2, h v hvImpl])
    obtain ⟨a, S, m, e2⟩ := submoduleMatrixEqAdd hw
    obtain ⟨m', e3Impl⟩ := distBoundEqMul_2 l b1Impl hT (isSymmInProof_3 subIsSymm m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, valueNeZero a, funext fun k => by
      rw [e1, Pi.smul_apply, e3Impl, vAddRingChar, e2, addEqMul, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (submoduleSubmoduleEqSubmodule l subIsSymm hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine mulNeZeroSmulSmul ?_ (powNeZeroDegreeIdentity dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (submoduleSubmoduleEqSubmodule l subIsSymm hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, valueNeZero (powBoundInProof_16 (α (i₀ c)) S), funext fun i =>
      (distBoundEqPowBound l b1Impl hT (isSymmInProof_3 subIsSymm m) (α i)).trans (by rw [powBoundIdentity_2 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end OptimalSubvarieties.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_17 {infinitePlaceInProof : ℕ} (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (go : InfinitePlaceValuationCondition infinitePlaceInProof) (al : InfinitePlaceSpecCondition infinitePlaceInProof) :
    InfinitePlaceClosedCondition_5 infinitePlaceInProof := fun g => SubringSubCondition_4.mono (SubringSubCondition_4.depGt (go g) (al g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ detEqUniv g r, ∀ p' ∈ detEqUniv g r, IdealIndRenameBindData (D.θ p) (D.θ p') → D.aevalIdentity_2 p' ⊆ D.aevalIdentity_2 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, ackMembershipMembership (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.extInProof_2 g r M c 𝒯 hg).fin
  have sp : ∀ γ, baseVarInProof γ → ∀ p ∈ detEqUniv g r, D.aevalIdentity_2 (arithmeticActionImpl γ.1 p) = arithmeticActionImpl γ.1 '' D.aevalIdentity_2 p := fun γ hγ p hp => by
    rw [distLeAdd.aevalIdentity_2, ← ((traceDivisibility G l hγ (derivationLie G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (baseVarInProof_3 l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← arithmeticActionIdentity G l (baseVarInProof_2 l h3) hγ h2.1, ← arithmeticActionIdentity G l hγ (baseVarInProof_2 l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← arithmeticActionIdentity G l (baseVarInProof_2 l h1) hγ h2.1, ← arithmeticActionIdentity G l hγ (baseVarInProof_2 l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, a4Impl, ackBound_2⟩ => ⟨W, a1, ackMembershipMembership a1.1 a2 hp (invNeZeroSmulSmul e),
    a3, a4Impl, e' ▸ ackBound_2⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (invNeZeroSmulSmul e))), fun γ hγ =>
      ⟨(closedIdentity G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, a4Impl, ackBound_2⟩ => ?_⟩⟩
  have hi := baseVarInProof_3 l hγ
  obtain ⟨-, b1Impl, b2Impl⟩ := closedIdentity G b hg D hi a1.1
  refine ⟨_, b1Impl a1, ⟨_, a2, arithmeticActionIdentity_2 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    a4Impl.trans b2Impl.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, arithmeticActionIdentity_2 G l hγ (wSubsetX_2 hV h.1)]
    exact h.1
  · have h := wSubsetX_2 a1.1 hT
    have := ackBound_2 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((closedIdentity G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (closedIdentity G b hg D hγ (cl p hp)).2.2 b2Impl.symm)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_18 {infinitePlaceInProof : ℕ} (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (a : subalgebraInProof_13) (go : InfinitePlaceValuationCondition infinitePlaceInProof)
    (al : InfinitePlaceSpecCondition infinitePlaceInProof) (am : InfinitePlaceMetricCondition infinitePlaceInProof) : InfinitePlaceClosedCondition_6 infinitePlaceInProof := fun g =>
    SubringSubCondition_4.mono (SubringSubCondition_4.depGt (SubringSubCondition_4.depGt (go g) (al g)) (am g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO hZImpl hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.extInProof_2 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.evalIffFilter hO.1)
  have c1 := compOfEqDifferentiableAtGt b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := submoduleSubmoduleMembership l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ optionEquivLeftEqZero D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, optionEquivLeftEqZero Z.β (co M p) i ≠ 0 ∧ optionEquivLeftEqZero Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((valueNeZero_13 c1 hc).and (valueNeZero_13 (evalMonomialMonomialGt c1 D.α) hi)).and
      ((eventually_all.2 fun i => (valueNeZero_13 (evalMonomialMonomialGt c1 Z.β) (hO.2 i).1).and (valueNeZero_13 (evalMonomialMonomialGt c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) hZImpl))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := compOfEqDifferentiableAtGt b hT M
  have c3Impl : OpensDifferentiableAtToMulData fun t => D.θ (T t) := evalMonomialMonomialGt c2 D.α
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := dimGt G (θ := D.θ) D.model c3Impl fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have ofNatCond : OpensDifferentiableAtToMulData fun t => F.totalDegreeEqAeval D.θ i₀ (T t) := fun i => (c3Impl i).fun_div (c3Impl i₀) fun t h => (h1 t h).1.2
  have ofNatCond_2 : OpensDifferentiableAtToMulData fun t => F.totalDegreeEqAeval (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have hValuationEqMax := (G.f.conjInProof_17 _ _ _ _ _ ofNatCond ofNatCond_2 submoduleInProof_20).2 fun j => ballEqZero k ofNatCond (f := fun t => F.totalDegreeEqAeval (co M) (none, c₀) (T t) j)
    (fun _ => ofNatCond_2 j) fun t ht => isAlgebraicGt_2 (x := D.θ (T t)) (h1 t ht).1.2
      (((b.conjInProof_11 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have ackBound_2 := a3 (0 + minpolyIdentity 𝔩 (T 0)) _ (finrankInProof_4 G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => evalRenameRenameMem l h a1 a2) hValuationEqMax
  have a4Impl := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) hValuationEqMax
  obtain ⟨𝔥, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := minpolyIdentityBound_7 l D.symm a1
  have addLePow := (ha r 𝔲 D).2 _ _ n1 n2Impl
  have mulLePow_4 := distLeAdd.aevalIdentityEqMinpolyIdentity l (ha r 𝔲 D) a1.1
  have coreInProof_4 : D.subMembershipSubalgebra _ := ⟨_, _, n1, n2Impl, rfl⟩
  refine ⟨W, w1Impl, w2Impl, submoduleExpSym V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.submoduleMatrixNoethLe G (((ha r 𝔲 D).1.least τ
    (wSubsetX_2 w1Impl.1 hτ)).2 ⟨coreInProof_4, submoduleExpSym _ ((ha r 𝔲 D).1.sub _ coreInProof_4).1.1 (fun t h => xMembership _ (submoduleSubmoduleInclusion toNNRealSubmodule _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [distLeAdd.zilberPinkConjectureEqToL, distLeAdd.isHomogeneousIdentity] at addLePow mulLePow_4 ⊢
  omega

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_20 {infinitePlaceInProof : ℕ} (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (go : InfinitePlaceValuationCondition infinitePlaceInProof) (ju : InfinitePlaceClosedCondition_6 infinitePlaceInProof)
    (jt : InfinitePlaceClosedCondition_5 infinitePlaceInProof) : InfinitePlaceClosedCondition_4 infinitePlaceInProof := fun g =>
    SubringSubCondition_4.mono (SubringSubCondition_4.depGt (SubringSubCondition_4.depGt (go g) (ju g)) (jt g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, jt⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.conjInProof_11 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, hZImpl⟩ := s1 _ hp
  obtain ⟨s3Impl, -, -, S, s4Impl, cardGt⟩ := s2 Z _ hZImpl
  obtain ⟨T, hT, e0, r1, -, r2, addBound⟩ := submoduleSubmoduleMembership l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ submoduleMatrix_6 ℂ 𝔲 ∧ p + distBound_6 g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (analyticAtGt_28 hT₁ s4Impl cardGt)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact yMemSubmoduleSubmodule _ hp)⟩
  rw [e0] at hp s3Impl t2 ⊢
  have m := fun T h => ((l.extInProof_3 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, toFunFinsupp⟩ : ∃ U : ℂ → Pt (g + r), ∀ t, U t = T t + distBound_6 g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, toFunFinsupp t⟩
  have a3 := matrixAddApply hT (fun t h => (r1 t h).2.1) toFunFinsupp
  have a4Impl := a1 0 z0
  have w := fun T T' h h' => ((l.extInProof_12 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.conjInProof_4 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((jt r 𝔲 D V hV _ hp).1 _ a4Impl.1 ((D.sep _ hp _ a4Impl.1).2 (xMembership _ a4Impl))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (s3Impl a4Impl) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [toFunFinsupp]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 b1Impl b2Impl => finrankInProof_4 G hT.1 a3 (r2 _ h2) (U := evalEqCoeff (𝔩 ⊓ lieInProof_2 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (addBound _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp a4Impl, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact yMemSubmoduleSubmodule _ (hT.2 t ht)
  rw [((l.extInProof_12 g r _ _ b1Impl).2.2.2.1 _ ((m _ a4Impl.1).1.inlEqMvPolynomial l)).2.2.1]
  exact ⟨evalRenameRenameMem l h b1Impl b2Impl, submoduleSpanMonoLe_2 le_sup_right _ (submoduleMatrixBound_3 l D.symm a4Impl.1 (uMembership_11 h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [toFunFinsupp, add_sub_cancel_left]; rfl⟩))⟩

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix SiegelModularVarieties
variable {g r M : ℕ}
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_24 (infinitePlaceInProof : ℕ) : InfinitePlaceMvPolynomialCondition_2 infinitePlaceInProof := by
  refine fun g M _ r 𝔲 D => ⟨fun T hT k e _ hk h0 h1 => ?_, fun i i' _ => elimIff_4.1 (D.hom i i')⟩
  classical
  let p : elimAddCases g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (e j).toNat
  let n : elimAddCases g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (-e j).toNat
  have d : ∀ j, (p j : ℤ) - n j = e j := fun j => Int.toNat_sub_toNat_neg _
  have l : DegreeSumCondition 𝔲 p n := elimIff_4.2 ⟨by
    simp only [← d, Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact_mod_cast h0, fun S hS => by simpa only [← d, Int.cast_sub, Int.cast_natCast] using h1 S hS⟩
  obtain ⟨γ, m, h2, h3⟩ := D.gen T hT {p, n} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, l, ⟨l.1.symm, fun S hS => (l.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨a, ha⟩ := h3 p (by simp)
  obtain ⟨b, hb⟩ := h3 n (by simp)
  have finsuppAntidiagIffDegree : ∀ (β : elimAddCases g r M →₀ ℕ) (a : Fin m → Fin D.n), β + γ = ∑ l, D.α (a l) →
      (∏ j, OptimalSubvarieties.co M T j ^ β j) * ∏ j, OptimalSubvarieties.co M T j ^ γ j = ∏ l, D.θ T (a l) := fun β a h => by
    simp only [distLeAdd.θ, optionEquivLeftEqZero, fun β : elimAddCases g r M →₀ ℕ => Finsupp.prod_fintype β (fun k e => OptimalSubvarieties.co M T k ^ e) fun _ => pow_zero _]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← Finsupp.add_apply, h, Finsupp.coe_finsetSum, Finset.sum_apply]
  have g0Impl : ∏ j, OptimalSubvarieties.co M T j ^ γ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    by_cases h : j ∈ γ.support
    · exact pow_ne_zero _ (h2 j h)
    · rw [Finsupp.notMem_support_iff.1 h, pow_zero]; exact one_ne_zero
  have z : ∀ (x : ℂ) (e : ℤ), x ^ e = x ^ e.toNat / x ^ (-e).toNat := fun x e => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e <;> simp
  rw [Finset.prod_congr rfl fun j _ => z _ (e j), Finset.prod_div_distrib, ← mul_div_mul_right _ _ g0Impl]
  refine (congrArg₂ (· / ·) (finsuppAntidiagIffDegree p a ha) (finsuppAntidiagIffDegree n b hb)).symm ▸ ?_
  beta_reduce
  rw [← Finset.prod_div_distrib]
  exact prod_mem fun l _ => hk (a l, b l)

end OptimalSubvarieties.ThetaGaloisOrbits.K
end
end

