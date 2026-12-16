import P.CurvesOverFunctionFields.LieDerivativeTraces.ShiftToNat

noncomputable section

open scoped Classical

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Finset EntrySubLeftInjTheory

theorem regAlgebraMap : EndConditionCondition_2 := by
  intro hSubmoduleLeM hAlgebraMapIdentity_8 hSp k A B ι _ _ _ Y n argInProof_2 Γ π D e r q T α N τ hG hT hα hτ
  obtain ⟨s, hs1, hs2Impl, hEquivIdentity, hSBound_4⟩ := hSp k A B ι Y n argInProof_2 Γ π D e r q hG
  obtain ⟨m, hm1, hm2Impl⟩ := hτ
  beta_reduce at hm1 hm2Impl
  obtain ⟨D0Impl, inlInr_2, hb0Impl⟩ := hT.indicatorIdentity
  have hoff : ∀ β ∈ argInProof_2, β ∉ D.image π := fun β hβ h => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact hG.off x hx hβ
  have hmkImpl : ∀ x ∈ D, ∀ i < 1 - (N : ℤ), α (π x) i = 0 := fun x hx i hi =>
    hα _ _ (by simp only [mem_image_of_mem π hx, ↓reduceIte]; exact hi)
  have hnd : ∀ β ∈ argInProof_2, ∀ i < 1, α β i = 0 := fun β hβ i hi =>
    hα _ _ (by simp only [hoff β hβ, hβ, ↓reduceIte]; exact hi)
  have hSubmoduleGtSubmoduleCard : ∀ β, β ∉ D.image π → β ∉ argInProof_2 → ∀ i < 0, α β i = 0 := fun β hb hβ i hi =>
    hα _ _ (by simp only [hb, hβ, ↓reduceIte]; exact hi)
  have hmarkImpl : ∀ x ∈ D, ∀ f, Y.G (π x) 0 f → Y.G (π x) (-N) (T f) := fun x hx f hf =>
    orderBound hAlgebraMapIdentity_8 hT hf (hmkImpl x hx) (by omega)
  have elimNode : ∀ β ∈ argInProof_2, ∀ f, Y.G β (-n) f → Y.G β (1 - n) (T f) := fun β hβ f hf =>
    valuationIdentityEqToFinset hAlgebraMapIdentity_8 hT hf (hnd β hβ) (by ring) (by omega)
  have hG0Impl : ∀ β ∉ D.image π, ∀ f, Y.G β 0 f → Y.G β 0 (T f) := fun β hb f hf => by
    by_cases hβ : β ∈ argInProof_2
    · exact orderBound hAlgebraMapIdentity_8 hT hf (hnd β hβ) (by omega)
    · exact valuationIdentityEqToFinset hAlgebraMapIdentity_8 hT hf (hSubmoduleGtSubmoduleCard β hb hβ) (by ring) (by omega)
  set S : Finset (B × ℕ) := D.image π ×ˢ range N ∪ argInProof_2 ×ˢ range (n - 1).toNat
  have hdisj : Disjoint (D.image π ×ˢ range N) (argInProof_2 ×ˢ range (n - 1).toNat) :=
    disjoint_left.2 fun y h1 h2 => hoff y.1 (mem_product.1 h2).1 (mem_product.1 h1).1
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : B × ℕ → M), ∑ y ∈ S, g y =
      ∑ x ∈ D, ∑ j ∈ range N, g (π x, j) + ∑ β ∈ argInProof_2, ∑ j ∈ range (n - 1).toNat, g (β, j) :=
    fun g => by
    rw [sum_union hdisj, sum_product, sum_image hG.inj, sum_product]
  have hSupportMembership_7 : ∀ g, (∀ y ∈ (Y.mNePolynomial g).support, y ∈ S) →
      s (Y.mNePolynomial g) = ∑ x ∈ D, ∑ j ∈ range N, Y.c (π x) (valuationSubringInProof_2 j) g • e x j := fun g hg => by
    have h1 : Y.mNePolynomial g = ∑ y ∈ S, Finsupp.single y (Y.mNePolynomial g y) := by
      conv_lhs => rw [← Finsupp.sum_single (Y.mNePolynomial g)]
      exact Finsupp.sum_of_support_subset _ hg _ fun _ _ => Finsupp.single_zero _
    rw [h1, map_sum, hsum]
    have h2 : ∑ β ∈ argInProof_2, ∑ j ∈ range (n - 1).toNat, s (Finsupp.single (β, j) (Y.mNePolynomial g (β, j))) = 0 :=
      sum_eq_zero fun β hβ => sum_eq_zero fun j hj => by
        rw [← Finsupp.smul_single_one, map_smul, hSBound_4 β hβ j (by have := mem_range.1 hj; omega), smul_zero]
    rw [h2, add_zero]
    refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, hEquivIdentity x hx j, Y.valuationSubringIdentity]
  have hArgMembership : ∀ f, (∀ β ∉ argInProof_2, Y.G β 0 f) → (∀ β ∈ argInProof_2, Y.G β (-n) f) →
      ∀ y ∈ (Y.mNePolynomial (T f)).support, y ∈ S := by
    rintro f h0 hn ⟨β, i⟩ hy
    rw [Finsupp.mem_support_iff, Y.valuationSubringIdentity] at hy
    by_cases hb : β ∈ D.image π
    · refine mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 ?_⟩)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      by_contra hi
      exact hy (hmarkImpl x hx f (h0 _ (hG.off x hx)) (valuationSubringInProof_2 i) (by unfold valuationSubringInProof_2; omega))
    · by_cases hβ : β ∈ argInProof_2
      · refine mem_union_right _ (mem_product.2 ⟨hβ, mem_range.2 ?_⟩)
        by_contra hi
        exact hy (elimNode β hβ f (hn β hβ) (valuationSubringInProof_2 i) (by unfold valuationSubringInProof_2; omega))
      · exact absurd (hG0Impl β hb f (h0 β hβ) (valuationSubringInProof_2 i) (by unfold valuationSubringInProof_2; omega)) hy
  have hq : ∀ i, q i ∈ Γ ∧ ∀ β ∉ argInProof_2, Y.G β 0 (q i) := fun i =>
    (hG.span (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have hE1 := (hSubmoduleLeM k A A).2.2.2.2.1 r q m ((LinearMap.id - s ∘ₗ Y.mNePolynomial) ∘ₗ T) hG.free (fun f => hs1 (T f))
    fun i => by
      change T (q i) - s (Y.mNePolynomial (T (q i))) = _
      rw [hSupportMembership_7 _ (hArgMembership _ (hq i).2 (hG.up _ (hq i).1))]
      exact sub_eq_of_eq_add (hm1 i)
  have hdiag : ∀ β j, Y.detEqFromCols T (Finsupp.single (β, j) 1) (β, j) = α β 1 * ((valuationSubringInProof_2 j + n : ℤ) : k) := by
    intro β j
    simp only [EvenAevalIdentityValuationData.detEqFromCols, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply, EvenAevalIdentityValuationData.valuationSubringIdentity,
      ↓reduceIte]
    change Y.m T β (valuationSubringInProof_2 j) (valuationSubringInProof_2 j) = _
    rw [hT.entry, sub_self, zero_add, mul_one]
  have hF := (hSubmoduleLeM k A A).2.2.2.2.2 (B × ℕ) S (Y.mNePolynomial ∘ₗ T ∘ₗ s - Y.detEqFromCols T) fun v => by
    rintro ⟨β, i⟩ hy
    by_contra hyS
    apply Finsupp.mem_support_iff.1 hy
    have hloc : ∀ f', Y.G β 0 f' → Y.c β (valuationSubringInProof_2 i) (T f') = 0 := by
      intro f' hf'
      by_cases hb : β ∈ D.image π
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        have hiN : N ≤ i := by
          by_contra h
          exact hyS (mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 (by omega)⟩))
        exact hmarkImpl x hx f' hf' (valuationSubringInProof_2 i) (by unfold valuationSubringInProof_2; omega)
      · exact hG0Impl β hb f' hf' (valuationSubringInProof_2 i) (by unfold valuationSubringInProof_2; omega)
    have h1 := ((hAlgebraMapIdentity_8 k A B Y).2.2 T D0Impl inlInr_2 hb0Impl).2.2.2 (s v) β i hloc
    change Y.mNePolynomial (T (s v)) (β, i) - Y.detEqFromCols T v (β, i) = 0
    rw [h1, show Y.detEqFromCols T (Y.mNePolynomial (s v)) (β, i) - Y.detEqFromCols T v (β, i) = -Y.detEqFromCols T (v - Y.mNePolynomial (s v)) (β, i) by
      rw [map_sub, Finsupp.sub_apply]; ring, neg_eq_zero, EvenAevalIdentityValuationData.detEqFromCols, Finsupp.linearCombination_apply,
      Finsupp.sum_apply]
    refine sum_eq_zero fun ⟨β', j⟩ hx => ?_
    obtain ⟨hx1, hx2⟩ := hs2Impl v _ hx
    dsimp only
    rw [Finsupp.smul_apply, Finsupp.filter_apply]
    split_ifs with hbx
    · simp only at hbx hx1 hx2
      subst hbx
      have hi : n ≤ (i : ℤ) + 1 := by
        by_contra h
        exact hyS (mem_union_right _ (mem_product.2 ⟨hx1, mem_range.2 (by omega)⟩))
      rw [Y.valuationSubringIdentity, smul_eq_mul]
      refine mul_eq_zero_of_right _ (valueEqZero_349 hAlgebraMapIdentity_8 hT (tMemE β (valuationSubringInProof_2 j)) fun l hl => ?_)
      rcases lt_or_ge (valuationSubringInProof_2 i - l + 1) 1 with h | h
      · rw [hnd β hx1 _ h, zero_mul]
      · have e1 : valuationSubringInProof_2 i - l + 1 = 1 := by unfold valuationSubringInProof_2 at *; omega
        have e2 : l + n * 1 = 0 := by unfold   valuationSubringInProof_2 at *; omega
        rw [e1, e2, Int.cast_zero, mul_zero]
    · rw [smul_zero]
  have hVolumeIdentity : linearMapTrace (Y.mNePolynomial ∘ₗ T ∘ₗ s - Y.detEqFromCols T) =
      ∑ x ∈ D, ∑ j ∈ range N, (Y.c (π x) (valuationSubringInProof_2 j) (T (e x j)) - α (π x) 1 * ((valuationSubringInProof_2 j + n : ℤ) : k)) +
        ∑ β ∈ argInProof_2, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((valuationSubringInProof_2 j + n : ℤ) : k)) := by
    rw [hF.2, hsum]
    congr 1
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
      change Y.mNePolynomial (T (s _)) _ - Y.detEqFromCols T _ _ = _
      rw [hEquivIdentity x hx j, Y.valuationSubringIdentity, hdiag]
    · refine sum_congr rfl fun β hβ => sum_congr rfl fun j hj => ?_
      change Y.mNePolynomial (T (s _)) _ - Y.detEqFromCols T _ _ = _
      rw [hSBound_4 β hβ j (by have := mem_range.1 hj; omega), map_zero, map_zero, Finsupp.zero_apply, zero_sub,
        hdiag]
  have hle : LinearMap.range (LinearMap.id - s ∘ₗ Y.mNePolynomial) ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩
    exact hs1 f
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  refine ⟨s, ⟨Submodule.finiteDimensional_of_le hle, ((hSubmoduleLeM k A A).2.2.2.2.2 (B × ℕ) (argInProof_2 ×ˢ range n.toNat)
    (LinearMap.id - Y.mNePolynomial ∘ₗ s) fun v y hy => ?_).1⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hs2Impl v y hy
    exact mem_product.2 ⟨h1, mem_range.2 (by omega)⟩
  · change 2 * (linearMapTrace ((LinearMap.id - s ∘ₗ Y.mNePolynomial) ∘ₗ T) + linearMapTrace (Y.mNePolynomial ∘ₗ T ∘ₗ s - Y.detEqFromCols T)) = _
    rw [hE1.2, hVolumeIdentity, hm2Impl]
    have h3 : ∑ β ∈ argInProof_2, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((valuationSubringInProof_2 j + n : ℤ) : k)) =
        -((∑ β ∈ argInProof_2, α β 1) * ∑ j ∈ range (n - 1).toNat, ((valuationSubringInProof_2 j + n : ℤ) : k)) := by
      simp only [sum_neg_distrib, ← mul_sum, ← sum_mul]
    rw [h3]
    linear_combination (-∑ β ∈ argInProof_2, α β 1) * triImpl (k := k) hG.pos

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
