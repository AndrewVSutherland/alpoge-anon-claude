import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
set_option autoImplicit false

noncomputable section

open Polynomial IntermediateField

namespace SmoothHypersurfaces

namespace FinrankSpanFinsetEqCardFinrankTheory

theorem submoduleInclusion_9 {C V : Type} [Field C] [AddCommGroup V] [Module C V] (Y : Set V) (b : ℕ)
    (h : ∀ s : Finset V, ↑s ⊆ Y → ∃ m ≤ b, ∃ v : Fin m → V, ∀ y ∈ s, y ∈ Submodule.span C (Set.range v)) :
    ∃ s : Finset V, ↑s ⊆ Y ∧ ∀ y ∈ Y, y ∈ Submodule.span C (s : Set V) := by
  obtain ⟨t, h1, h2, h3⟩ := exists_linearIndependent C Y
  have h3Impl : LinearIndepOn C id t := h3
  have fin : t.Finite := by
    by_contra inf
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq inf (b + 1)
    obtain ⟨m, hm, v, hvImpl⟩ := h s (hs.trans h1)
    have e : (s : Set V).finrank C = s.card := finrank_span_finset_eq_card (h3Impl.mono hs)
    have l1 : (Set.range v).finrank C ≤ Fintype.card (Fin m) := finrank_range_le_card v
    haveI : Module.Finite C (Submodule.span C (Set.range v)) := Module.Finite.span_of_finite C (Set.finite_range v)
    have l2Impl : (s : Set V).finrank C ≤ (Set.range v).finrank C := Submodule.finrank_mono (Submodule.span_le.2 hvImpl)
    rw [Fintype.card_fin] at l1
    omega
  refine ⟨fin.toFinset, by rwa [fin.coe_toFinset], fun y hy => ?_⟩
  rw [fin.coe_toFinset, h2]
  exact Submodule.subset_span hy

theorem submoduleMembership_128 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M C : IntermediateField K Ω) [FiniteDimensional K M]
    (H : Subgroup (M ≃ₐ[K] M)) (h : ∀ y : M, y ∈ fixedField H → (y : Ω) ∈ C) :
    ∃ v : Fin (Nat.card H) → Ω, ∀ y ∈ M, y ∈ Submodule.span C (Set.range v) := by
  let bbImpl := Module.finBasisOfFinrankEq (fixedField H) M (finrank_fixedField_eq_card H)
  refine ⟨fun i => (bbImpl i : Ω), fun y hy => ?_⟩
  have e := congrArg M.val (bbImpl.sum_repr ⟨y, hy⟩)
  rw [map_sum] at e
  have e' : M.val ⟨y, hy⟩ = y := rfl
  rw [← e', ← e]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ (⟨((bbImpl.repr ⟨y, hy⟩ i : M) : Ω), h _ (bbImpl.repr ⟨y, hy⟩ i).2⟩ : C)
    (Submodule.subset_span ⟨i, rfl⟩)

theorem cardNeOne {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω) (s : Finset Ω) (r : ℕ)
    (hM : M = adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω)) (hr : ∀ y ∈ s, (minpoly K y).natDegree ≤ r)
    (a : M ≃ₐ[K] M) (ha : a ≠ 1) :
    ∃ (X : Type) (_ : Finite X) (f : (M ≃ₐ[K] M) →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1 := by
  obtain ⟨z, y, hy, hz, ne⟩ : ∃ z : M, ∃ y ∈ s, (z : Ω) ∈ (minpoly K y).rootSet Ω ∧ a z ≠ z := by
    by_contra no
    refine ha (AlgEquiv.ext fun x => ?_)
    have e : (a : M →ₐ[K] M) = AlgHom.id K M := by
      refine algHom_ext_of_eq_adjoin K hM fun x hx => ?_
      by_contra ne
      obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.1 hx
      exact no ⟨_, y, hy, hz, ne⟩
    exact DFunLike.congr_fun e x
  have sub : MulAction.orbit (M ≃ₐ[K] M) z ⊆ (minpoly K y).rootSet M := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨p0, e⟩ := mem_rootSet.1 hz
    refine mem_rootSet.2 ⟨p0, ?_⟩
    have e1 : aeval z (minpoly K y) = 0 := by
      apply M.val.injective
      have := aeval_algHom_apply M.val z (minpoly K y)
      exact this.symm.trans (e.trans (map_zero M.val).symm)
    have e2 := aeval_algHom_apply g z (minpoly K y)
    rw [e1, map_zero] at e2
    exact e2
  have fin := (rootSet_finite (minpoly K y) M).subset sub
  refine ⟨MulAction.orbit (M ≃ₐ[K] M) z, fin, MulAction.toPermHom _ _, ?_, fun e => ne ?_⟩
  · exact ((Set.ncard_le_ncard sub (rootSet_finite _ _)).trans (ncard_rootSet_le _ _)).trans (hr y hy)
  · exact congrArg Subtype.val (DFunLike.congr_fun e ⟨z, MulAction.mem_orbit_self z⟩)

end FinrankSpanFinsetEqCardFinrankTheory

theorem genHaveIMap : PlaceSubmoduleCondition → RatFuncIsAlgClosureCondition → EquivPermCondition_7 → NumberFieldHeightOneSpectrum := by
  intro hull gen gb k Ω _ _ _ _ _ _ _ T r hT
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero (RatFunc k) := charZero_of_injective_ringHom (algebraMap k (RatFunc k)).injective
  obtain ⟨n, hn⟩ := gen k Ω T hT
  obtain ⟨b, hb⟩ := gb n r
  obtain ⟨s, hs, sp⟩ := FinrankSpanFinsetEqCardFinrankTheory.submoduleInclusion_9 (C := intermediateFieldRatFunc_2 k Ω) {y : Ω | (minpoly (RatFunc k) y).natDegree ≤ r ∧ ValuationSubringIdealCondition T y} b (by
    intro s hs
    obtain ⟨M, hM, fd, ga, -, -, existsMvPolynomialTotalDegree⟩ := hull (RatFunc k) Ω T s fun y hy => (hs hy).2
    obtain ⟨g, hg⟩ := hn M existsMvPolynomialTotalDegree
    obtain ⟨v, hvImpl⟩ := FinrankSpanFinsetEqCardFinrankTheory.submoduleMembership_128 M (intermediateFieldRatFunc_2 k Ω) (Subgroup.closure (Set.range g)) fun y hy =>
      hg y fun i => (mem_fixedField_iff _ y).1 hy (g i) (Subgroup.subset_closure ⟨i, rfl⟩)
    refine ⟨_, hb _ g (FinrankSpanFinsetEqCardFinrankTheory.cardNeOne M s r hM fun y hy => (hs hy).1), v, fun y hy => hvImpl y ?_⟩
    rw [hM]
    refine subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨y, hy, mem_rootSet.2 ⟨?_, minpoly.aeval _ _⟩⟩)
    exact minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)
  refine ⟨s, fun y hy => (hs hy).2, fun y h1 h2 => ?_⟩
  refine Submodule.span_induction (p := fun x _ => x ∈ adjoin (RatFunc k) (s : Set Ω) ⊔ intermediateFieldRatFunc_2 k Ω)
    (fun x hx => (le_sup_left : adjoin (RatFunc k) (s : Set Ω) ≤ _) (subset_adjoin _ _ hx)) (zero_mem _)
    (fun x x' _ _ => add_mem) (fun c x _ hx => ?_) (sp y ⟨h1, h2⟩)
  exact mul_mem ((le_sup_right : intermediateFieldRatFunc_2 k Ω ≤ _) c.2) hx

end SmoothHypersurfaces
