module

public import P.SerreUniformityBounds.NonarchimedeanTorsion.ExistsIsNonarchimedeanIsAlgClosure
public import P.SerreUniformityBounds.NonarchimedeanTorsion.ExistsNumberFieldOfModuleFinite

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Module Polynomial

variable {F : Type} [Field F]

private theorem FixingSubgroupCondition.valuationLeMul {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (hvImpl : IsNonarchimedean v)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : FixingSubgroupCondition K v σ)
    {x : AlgebraicClosure F} (hx : v x ≤ 1) : v (σ x) ≤ 1 := by
  have h : σ x = (σ x - x) + x := by ring
  rw [h]
  exact (hvImpl _ _).trans (max_le (hσ.2 x hx).le hx)

private theorem FixingSubgroupCondition.mul {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (hvImpl : IsNonarchimedean v)
    {σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : FixingSubgroupCondition K v σ)
    (hτ : FixingSubgroupCondition K v τ) : FixingSubgroupCondition K v (σ * τ) := by
  refine ⟨K.fixingSubgroup.mul_mem hσ.1 hτ.1, fun x hx => ?_⟩
  have h : (σ * τ) x - x = (σ (τ x) - τ x) + (τ x - x) := by
    rw [AlgEquiv.mul_apply]; ring
  rw [h]
  exact lt_of_le_of_lt (hvImpl _ _) (max_lt (hσ.2 _ (hτ.valuationLeMul hvImpl hx)) (hτ.2 x hx))

private theorem minpolyRootSetEq (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (x : AlgebraicClosure F) :
    {y | ∃ σ, FixingSubgroupCondition K v σ ∧ σ x = y}.Finite := by
  refine ((minpoly F x).rootSet (AlgebraicClosure F)).toFinite.subset ?_
  rintro _ ⟨σ, -, rfl⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem prodIdentity_136 {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (hvImpl : IsNonarchimedean v)
    (x : AlgebraicClosure F) (s : Finset (AlgebraicClosure F))
    (hs : ∀ y, y ∈ s ↔ ∃ σ, FixingSubgroupCondition K v σ ∧ σ x = y)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : FixingSubgroupCondition K v σ) :
    σ (∏ y ∈ s, y) = ∏ y ∈ s, y := by
  classical
  have hsub : s.image σ ⊆ s := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨τ, hτ, rfl⟩ := (hs y).1 hy
    exact (hs _).2 ⟨σ * τ, hσ.mul hvImpl hτ, rfl⟩
  have himage : s.image σ = s :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective s σ.injective).ge
  rw [map_prod]
  conv_rhs => rw [← himage]
  rw [Finset.prod_image fun a _ b _ h => σ.injective h]

private theorem finrankEqAlgebraMap_2 [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hK : FiniteDimensional F K)
    (hvImpl : IsNonarchimedeanAlgebraicClosure w v D) (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
      (∀ y, y ∈ s ↔ ∃ σ, FixingSubgroupCondition K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
        v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c) := by
  classical
  have hna : IsNonarchimedean v := hvImpl.1
  set s := (minpolyRootSetEq K v x).toFinset with hs_defImpl
  have hs : ∀ y, y ∈ s ↔ ∃ σ, FixingSubgroupCondition K v σ ∧ σ x = y := fun y => by
    rw [hs_defImpl, Set.Finite.mem_toFinset]; rfl
  set M : IntermediateField F (AlgebraicClosure F) := K ⊔ IntermediateField.adjoin F {x}
  have isIntegralInProof_186 : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional isIntegralInProof_186
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_sup _ _
  set N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F M (AlgebraicClosure F)
  have eNNRealOfReal_11 : FiniteDimensional F N := normalClosure.is_finiteDimensional F M _
  have hNormalEqNormalClosure : Normal F N := normalClosure.normal F M _
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  have hKN : K ≤ N := le_sup_left.trans hMN
  have hxNImpl : x ∈ N := hMN (le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self F x))
  have matrixCondition_91 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ z ∈ N, σ z ∈ N := by
    intro σ z hz
    exact (IntermediateField.normal_iff_forall_map_le.1 hNormalEqNormalClosure (σ : _ →ₐ[F] _))
      ((IntermediateField.mem_map N).2 ⟨z, hz, rfl⟩)
  have minpolyInProof_4 : (∏ y ∈ s, y) ∈ N := by
    refine N.prod_mem fun y hy => ?_
    obtain ⟨σ, -, rfl⟩ := (hs y).1 hy
    exact matrixCondition_91 σ x hxNImpl
  obtain ⟨k, hKBound, hk⟩ :=
      existsNumberFieldOfModuleFinite K N w v D eNNRealOfReal_11 hNormalEqNormalClosure hKN hvImpl _ minpolyInProof_4 fun τ hFixingSubgroupMembership hτ => by
    obtain ⟨σ, hσ, hστ⟩ := existsIsNonarchimedeanIsAlgClosure K N w v D hNormalEqNormalClosure hKN hvImpl τ hFixingSubgroupMembership hτ
    rw [← hστ _ minpolyInProof_4]
    exact prodIdentity_136 hna x s hs hσ
  obtain ⟨s', c, hs', hc⟩ := hvImpl.2.2.2.2 k
  have hAevalEqAlgebraMap_3 : ∀ y ∈ s', v y = v k := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := (hs' y).1 hy
    exact hvImpl.2.2.2.1 σ hσ k
  have hprodImpl : v (∏ y ∈ s', y) = v k ^ s'.card := by
    rw [map_prod, Finset.prod_congr rfl hAevalEqAlgebraMap_3, Finset.prod_const]
  have hRangeEqMemRange : k ∈ s' := (hs' k).2 ⟨1, hvImpl.2.1, rfl⟩
  have hroots : s' ⊆ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset := by
    intro y hy
    obtain ⟨σ, -, rfl⟩ := (hs' y).1 hy
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral k), ?_⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hcard : s'.card ≤ finrank F K := by
    calc s'.card ≤ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset.card :=
          Finset.card_le_card hroots
      _ ≤ Multiset.card ((minpoly F k).aroots (AlgebraicClosure F)) := Multiset.toFinset_card_le _
      _ ≤ ((minpoly F k).map (algebraMap F (AlgebraicClosure F))).natDegree := card_roots' _
      _ = (minpoly F k).natDegree := natDegree_map _
      _ = (minpoly F (⟨k, hKBound⟩ : K)).natDegree := by rw [IntermediateField.minpoly_eq]
      _ ≤ finrank F K := minpoly.natDegree_le _
  refine ⟨s, c, s'.card, hs, Finset.card_pos.2 ⟨k, hRangeEqMemRange⟩, hcard, ?_⟩
  rw [hk, ← hprodImpl, hc]

theorem corollariesInProof_278 : NumberFieldIntermediateField_19 := by
  intro F _ _ K w v D hK hvImpl x
  exact finrankEqAlgebraMap_2 K w v D hK hvImpl x

end Corollaries
