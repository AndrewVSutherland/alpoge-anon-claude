import P.FaltingsHeightBounds.SemiabelianReduction.AbcAndLogarithmicRadicalBound

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open Function

namespace cardRange

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
theorem charPInProof_4 : CharP (ValuationSubringIdealCondition_2 k) p :=
  charP_of_injective_algebraMap (algebraMap k (ValuationSubringIdealCondition_2 k)).injective p

theorem xMemAbcAndLogarithmicRadicalBound (u : ValuationSubringIdealCondition_2 k) {x : ValuationSubringIdealCondition_2 k} (hx : IsAlgebraic k x) :
    x ∈ abc_and_logarithmicRadicalBound u :=
  hx.isIntegral.tower_top

theorem xIdentity_137 {s : Set (ValuationSubringIdealCondition_2 k)} (σ : subgroupInProof_28 s) {x : ValuationSubringIdealCondition_2 k}
    (hx : IsAlgebraic k x) : σ.1 x = x := by
  have h : σ.1 ∈ fixingSubgroup (ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k)
      (insert (existsArithmeticAbelianHeights k) s ∪ {x | IsAlgebraic k x}) := σ.2
  have := (mem_fixingSubgroup_iff _).mp h x (Or.inr hx)
  rwa [AlgEquiv.smul_def] at this

theorem finrankLeNcard (coeffEqSupport : FlatIntermediateFieldCondition) (contDiffAtIdentity : CorollariesCondition_43) {s : Set (ValuationSubringIdealCondition_2 k)}
    (v : Finset (ValuationSubringIdealCondition_2 k))
    (hvImpl : ∀ y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), ∀ y' ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹,
      (∀ σ ∈ subgroupInProof_28 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k),
        ∃ a' ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹, (∀ σ ∈ subgroupInProof_28 s, σ a = a) ∧
          (y - y') ^ p ^ i - a - a' ∈
            Submodule.span (algebraicClosure k (ValuationSubringIdealCondition_2 k)) (v : Set (ValuationSubringIdealCondition_2 k)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (χ : ι → (subgroupInProof_28 s →* Multiplicative (ZMod p)))
    (hχ : ∀ j, CoeffEvalCondition_2 (χ j)) (τ : ι → subgroupInProof_28 s)
    (hτ : ∀ i j, (χ j (τ i)).toAdd = if i = j then 1 else 0) :
    Fintype.card ι ≤ v.card := by
  have := charPInProof_4 (k := k) (p := p)
  choose y hy hAlgebraMapNeMapZero_2 using fun j => contDiffAtIdentity k p s (χ j) (existsArithmeticAbelianHeights k) (Or.inl rfl) (hχ j)
  choose y' hy' hHy_7 using fun j => contDiffAtIdentity k p s (χ j) (existsArithmeticAbelianHeights k)⁻¹ (Or.inr rfl) (hχ j)
  have hfix : ∀ j, ∀ σ ∈ subgroupInProof_28 s, σ (y j - y' j) = y j - y' j := by
    intro j σ hσ
    have h1 := hAlgebraMapNeMapZero_2 j ⟨σ, hσ⟩
    have h2 := hHy_7 j ⟨σ, hσ⟩
    dsimp only at h1 h2
    rw [map_sub]
    linear_combination h1 - h2
  choose i a ha a' ha' hIndexEqResolveLeft hw using fun j => hvImpl (y j) (hy j) (y' j) (hy' j) (hfix j)
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hnot : ¬ LinearIndependent (algebraicClosure k (ValuationSubringIdealCondition_2 k))
      (fun j => (⟨_, hw j⟩ : Submodule.span (algebraicClosure k (ValuationSubringIdealCondition_2 k))
        (v : Set (ValuationSubringIdealCondition_2 k)))) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 := finrank_span_finset_le_card (R := algebraicClosure k (ValuationSubringIdealCondition_2 k)) v
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  obtain ⟨g, hg, j0Impl, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hg' : ∑ j, (g j : ValuationSubringIdealCondition_2 k) * ((y j - y' j) ^ p ^ i j - a j - a' j) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum, Algebra.smul_def] using this
  set c := ∑ j, (g j : ValuationSubringIdealCondition_2 k) * (y j ^ p ^ i j - a j) with hc
  have hc' : c = ∑ j, (g j : ValuationSubringIdealCondition_2 k) * (y' j ^ p ^ i j + a' j) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_pow_char_pow]
    ring
  have hIsAlgebraicEqMemAlgebraicClosure : ∀ j, IsAlgebraic k (g j : ValuationSubringIdealCondition_2 k) := fun j => mem_algebraicClosure_iff.mp (g j).2
  have hCNotMemAdjoin : c ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (xMemAbcAndLogarithmicRadicalBound _ (hIsAlgebraicEqMemAlgebraicClosure j))
      (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (hy j) _) (ha j))
  have hCBound_2 : c ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹ := by
    rw [hc']
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (xMemAbcAndLogarithmicRadicalBound _ (hIsAlgebraicEqMemAlgebraicClosure j))
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ (hy' j) _) (ha' j))
  have cardInProof_127 := xIdentity_137 (τ j0Impl) (coeffEqSupport k c hCNotMemAdjoin hCBound_2)
  have hstepImpl : ∀ j, (τ j0Impl).1 (y j) = y j + if j0Impl = j then 1 else 0 := by
    intro j
    have h := hAlgebraMapNeMapZero_2 j (τ j0Impl)
    rw [hτ] at h
    split_ifs at h ⊢ with hj
    · simp only [ZMod.val_one, Nat.cast_one] at h
      linear_combination h
    · simp only [ZMod.val_zero, Nat.cast_zero] at h
      linear_combination h
  have e : ∀ j, (τ j0Impl).1 ((g j : ValuationSubringIdealCondition_2 k) * (y j ^ p ^ i j - a j)) =
      (g j : ValuationSubringIdealCondition_2 k) * (y j ^ p ^ i j - a j) + if j0Impl = j then (g j : ValuationSubringIdealCondition_2 k) else 0 := by
    intro j
    rw [map_mul, map_sub, map_pow, hstepImpl, xIdentity_137 (τ j0Impl) (hIsAlgebraicEqMemAlgebraicClosure j), hIndexEqResolveLeft j _ (τ j0Impl).2,
      add_pow_char_pow]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    ring
  have homogeneousComponentMemMove : (τ j0Impl).1 c = c + (g j0Impl : ValuationSubringIdealCondition_2 k) := by
    rw [hc, map_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp
  have h0 : (g j0Impl : ValuationSubringIdealCondition_2 k) = 0 := by
    have := homogeneousComponentMemMove.symm.trans cardInProof_127
    simpa using this
  exact hj0 (by simpa using h0)

end cardRange

open cardRange in
theorem cardRange : ArithmeticAbelianHeightsCondition_198 := by
  intro coeffEqSupport contDiffAtIdentity basInProof k _ p _ _ s hs
  obtain ⟨v, hvImpl⟩ := basInProof k p s hs
  refine ⟨p ^ v.card, fun M _ χ hp hχ => ?_⟩
  classical
  let H := χ.range
  have hexpImpl : ∀ x : Additive H, p • x = 0 := by
    intro x
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (Additive.toMul x).2
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [toMul_nsmul, toMul_zero, SubgroupClass.coe_pow, OneMemClass.coe_one, ← hσ, hp σ]
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule hexpImpl
  have hind : ∀ t : Finset (Additive H),
      (LinearIndependent (ZMod p) fun i : t => (i : Additive H)) → t.card ≤ v.card := by
    intro t ht
    have ht' : LinearIndepOn (ZMod p) id (t : Set (Additive H)) := ht
    have hsub := ht'.subset_extend (Set.subset_univ _)
    let e : t → ↥(ht'.extend (Set.subset_univ _)) := fun x => ⟨x.1, hsub x.2⟩
    let ψ : t → (subgroupInProof_28 s →* Multiplicative (ZMod p)) := fun x =>
      (AddMonoidHom.toMultiplicativeRight
        ((Module.Basis.extend ht').coord (e x)).toAddMonoidHom).comp χ.rangeRestrict
    choose τ hτ using fun x : t => χ.rangeRestrict_surjective (Additive.toMul x.1)
    have key := finrankLeNcard coeffEqSupport contDiffAtIdentity v hvImpl ψ ?_ τ ?_
    · simpa using key
    · intro x
      obtain ⟨⟨s', hs', h1⟩, h2⟩ := hχ
      refine ⟨⟨s', hs', fun σ hσ => ?_⟩, fun σ O hO hc => ?_⟩
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h1 σ hσ)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h2 σ O hO hc)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
    · intro x y
      simp only [ψ, MonoidHom.comp_apply, AddMonoidHom.toMultiplicativeRight_apply_apply,
        toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, hτ x]
      have hb := Module.Basis.extend_apply_self ht' (e x)
      rw [show Additive.ofMul (Additive.toMul x.1) = ((e x : _) : Additive H) from rfl, ← hb,
        Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      by_cases hxy : x = y
      · subst hxy
        simp
      · have hNeInProof : e x ≠ e y := by
          intro h
          have h2 := congrArg Subtype.val h
          exact hxy (Subtype.ext h2)
        simp [hxy, hNeInProof]
  have hrank := rank_le hind
  have hlt : Module.rank (ZMod p) (Additive H) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0)
  have hmf : Module.Finite (ZMod p) (Additive H) :=
    (@Module.rank_lt_aleph0_iff (ZMod p) (Additive H) _ _ _ (Module.Free.of_divisionRing _ _)
      _).mp hlt
  have hfr := Module.finrank_le_of_rank_le hrank
  have hcard := @Module.natCard_eq_pow_finrank (ZMod p) (Additive H) _ _ _ hmf
  have : Finite (Additive H) := @Module.finite_of_finite (ZMod p) (Additive H) _ _ _ _ hmf
  have : Finite H := (inferInstance : Finite (Additive H))
  have hfin : (Set.range χ).Finite := by
    rw [← MonoidHom.coe_range]
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, ← MonoidHom.coe_range]
  have hH : Nat.card (↥(χ.range : Set M)) = Nat.card (Additive H) := rfl
  rw [hH, hcard, Nat.card_zmod]
  exact_mod_cast Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfr

end Arithmetic.AbelianHeights.Semiabelian
