module
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit

@[expose] public section

noncomputable section
namespace Arithmetic.V.SpaceAnalyticAtCondition
open Polynomial IntermediateField

theorem strictInProof_3 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) :
    ValuationStrictCondition O strict D 0 := by
  constructor
  · simp
  · intro _ h
    simp at h

theorem derivativeEqProd {M : Type} [Field M] (x : M) (R : Multiset M) :
    (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval x = (R.map fun y => x - y).prod := by
  simp [derivative_mul, eval_multiset_prod, Multiset.map_map]

theorem strictInProof_4 (simple : CharZeroValuationSubringCondition_2) (matrixInProof_15 : ValuationSubringMultisetCondition) {M : Type} [Field M] [CharZero M]
    (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) (x : M) (R : Multiset M) (hx : x ≠ 0)
    (hR : x ∉ R) (hvImpl : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y))
    (hc : ∀ i j, ValuationStrictCondition O strict D (((X - C x) * (R.map fun y => X - C y).prod).coeff i /
      ((X - C x) * (R.map fun y => X - C y).prod).coeff j)) : ValuationStrictCondition O strict D x := by
  have hNeInProof : (R.map fun y => x - y).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 h
    refine hR ?_
    rw [sub_eq_zero.1 hxy]
    exact hy
  refine simple M O strict D _ x (by simp) ?_ (fun j => ?_) hc
  · rw [derivativeEqProd]
    exact mul_ne_zero hx hNeInProof
  · rw [derivativeEqProd]
    exact matrixInProof_15 M O x R hvImpl j

theorem strictInProof_5 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (x a : M) (hx : x ≠ 0) (hlt : O.valuation (x - a) < O.valuation x) (hxa : ValuationStrictCondition O strict D (x - a))
    (ha : ValuationStrictCondition O strict D a) : ValuationStrictCondition O strict D x := by
  have hva : O.valuation a = O.valuation x := by
    simpa using O.valuation.map_sub_eq_of_lt_left hlt
  by_cases h0 : x - a = 0
  · rwa [sub_eq_zero.1 h0]
  have hvx : O.valuation x ≠ 0 := O.valuation.ne_zero_iff.2 hx
  have ha0 : a ≠ 0 := fun h => hvx (by rw [← hva, h, map_zero])
  have e : D x / x = D (x - a) / (x - a) * ((x - a) / x) + D a / a * (a / x) := by
    rw [map_sub]
    field_simp
    ring
  have h1 : O.valuation (D (x - a) / (x - a) * ((x - a) / x)) < 1 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul_left hxa.1 _) ?_
    rw [one_mul, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvx)]
    exact hlt
  have h2 : O.valuation (D a / a * (a / x)) = O.valuation (D a / a) := by
    rw [map_mul, map_div₀ _ a x, hva, div_self hvx, mul_one]
  refine ⟨?_, fun hs h => ?_⟩
  · rw [e]
    exact O.valuation.map_add_le h1.le (h2.trans_le ha.1)
  · rw [e]
    exact O.valuation.map_add_lt h1 (h2.trans_lt (ha.2 hs (hva.trans h)))

theorem strictCoeff {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (P : M[X]) (i j : ℕ) (h : i ∈ P.support → j ∈ P.support → ValuationStrictCondition O strict D (P.coeff i / P.coeff j)) :
    ValuationStrictCondition O strict D (P.coeff i / P.coeff j) := by
  by_cases hi : P.coeff i = 0
  · rw [hi, zero_div]
    exact strictInProof_3 O strict D
  by_cases hj : P.coeff j = 0
  · rw [hj, div_zero]
    exact strictInProof_3 O strict D
  exact h (mem_support_iff.2 hi) (mem_support_iff.2 hj)

theorem prodIdentity_53 {M : Type} [Field M] (x a : M) (R : Multiset M) :
    ((X - C x) * (R.map fun y => X - C y).prod).comp (X + C a) =
      (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
  have h : ∀ b : M, (X - C b).comp (X + C a) = X - C (b - a) := fun b => by
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  rw [mul_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h]

theorem simpleMatrix : ArithmeticCondition_566 := by
  intro simple matrixInProof_15 isOpenMemTarget M _ _ _ O hO K₀ x hx
  classical
  suffices H : ∀ N : ℕ, ∀ x : M, IsIntegral K₀ x → (minpoly K₀ x).natDegree = N →
      ∃ finiteSet_2 : Finset M, (∀ g ∈ finiteSet_2, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ finiteSet_2, ValuationStrictCondition O strict D g) →
        ValuationStrictCondition O strict D x from H _ x hx.isIntegral rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hxi hN
  by_cases hx0 : x = 0
  · exact ⟨∅, by simp, fun strict D _ => hx0 ▸ strictInProof_3 O strict D⟩
  set F := (minpoly K₀ x).map (algebraMap K₀ M) with hF
  have hmonImpl : F.Monic := (minpoly.monic hxi).map _
  have oneLeExpExp : x ∈ F.roots :=
    (mem_roots hmonImpl.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, injectiveAlgebraMap_26⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase oneLeExpExp).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ M))
    rw [← hF, injectiveAlgebraMap_26] at h
    exact (Multiset.nodup_cons.1 h).1
  have hSubMemIdeal : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic hmonImpl
    rwa [injectiveAlgebraMap_26, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases hfarImpl : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine ⟨(F.support ×ˢ F.support).image fun ijImpl => F.coeff ijImpl.1 / F.coeff ijImpl.2, ?_, ?_⟩
    · intro g hg
      obtain ⟨ijImpl, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hF, coeff_map, coeff_map]
      exact K₀.div_mem (Subtype.prop _) (Subtype.prop _)
    · intro strict D hD
      refine strictInProof_4 simple matrixInProof_15 O strict D x R hx0 hxR hfarImpl fun i j => ?_
      rw [← hSubMemIdeal]
      exact strictCoeff O strict D F i j fun hi hj =>
        hD _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩)
  simp only [not_forall, not_le] at hfarImpl
  obtain ⟨y₁, hStrict_3, hy₁⟩ := hfarImpl
  obtain ⟨y₀, hToFinsetExistsMinImage_2, hminImpl⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 hStrict_3⟩
  rw [Multiset.mem_toFinset] at hToFinsetExistsMinImage_2
  have hminImpl_2 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => hminImpl y (Multiset.mem_toFinset.2 hy)
  have hStrict : y₀ ≠ x := fun h => hxR (h ▸ hToFinsetExistsMinImage_2)
  have hlt : O.valuation (x - y₀) < O.valuation x := (hminImpl_2 y₁ hStrict_3).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := isOpenMemTarget M O hO x y₀ R hToFinsetExistsMinImage_2 hStrict hminImpl_2
  rw [← hSubMemIdeal, hF, derivative_map, eval_map_algebraMap] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have hd0Impl : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, hd0Impl, ha⟩
  have hMinpolyIdentity_14 : (minpoly K₀ a).natDegree < N := by
    rw [← hN]
    exact (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) hd0Impl).trans_lt (natDegree_derivative_lt hf1)
  obtain ⟨hStrict_5, hStrict_4, hZModIdentity_49⟩ := ih _ hMinpolyIdentity_14 a hai rfl
  have : FiniteDimensional K₀ (adjoin K₀ {a}) := adjoin.finiteDimensional hai
  have : Module.Free K₀ (adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  have hL : ∀ c ∈ adjoin K₀ {a}, ∃ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₀) ∧
      ∀ strict D, (∀ g ∈ Ξ, ValuationStrictCondition O strict D g) → ValuationStrictCondition O strict D c := by
    intro c hc
    refine ih _ ?_ c ((isIntegral_iff (x := (⟨c, hc⟩ : adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _)) rfl
    calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : adjoin K₀ {a})).natDegree := by rw [minpoly_eq]
      _ ≤ Module.finrank K₀ (adjoin K₀ {a}) := minpoly.natDegree_le _
      _ < N := (adjoin.finrank hai).trans_lt hMinpolyIdentity_14
  choose! finiteSet_6 strictInProof_8 strictInProof_7 using hL
  set G := (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod with hG
  have logMax_19 : ∀ i, G.coeff i ∈ adjoin K₀ {a} := by
    intro i
    have e : G = (((minpoly K₀ x).map (algebraMap K₀ (adjoin K₀ {a}))).comp
        (X + C (⟨a, mem_adjoin_simple_self K₀ a⟩ : adjoin K₀ {a}))).map (algebraMap (adjoin K₀ {a}) M) := by
      rw [hG, ← prodIdentity_53, ← hSubMemIdeal, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hEncodeBoundDistinct : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 hStrict.symm ((Valuation.zero_iff _).1 hva.symm)
  refine ⟨hStrict_5 ∪ (G.support ×ˢ G.support).biUnion fun ijImpl => finiteSet_6 (G.coeff ijImpl.1 / G.coeff ijImpl.2), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · exact hStrict_4 g hg
    · obtain ⟨ijImpl, -, hg⟩ := Finset.mem_biUnion.1 hg
      exact strictInProof_8 _ ((adjoin K₀ {a}).div_mem (logMax_19 _) (logMax_19 _)) g hg
  intro strict D hD
  have hStrictIdentity := hZModIdentity_49 strict D fun g hg => hD g (Finset.mem_union_left _ hg)
  refine strictInProof_5 O strict D x a hx0 (hva.trans_lt hlt) ?_ hStrictIdentity
  refine strictInProof_4 simple matrixInProof_15 O strict D (x - a) (R.map fun y => y - a) hEncodeBoundDistinct ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact hminImpl_2 y hy
  · exact strictCoeff O strict D G i j fun hi hj =>
      strictInProof_7 _ ((adjoin K₀ {a}).div_mem (logMax_19 i) (logMax_19 j)) strict D fun g hg =>
        hD g (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, hg⟩))

end Arithmetic.V.SpaceAnalyticAtCondition
