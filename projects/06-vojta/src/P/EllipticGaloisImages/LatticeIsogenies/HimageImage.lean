module
public import P.EllipticGaloisImages.LatticeIsogenies.AlgebraMapIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.AlgebraMapEqP

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Galois

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
  (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

omit [NumberField F] in
private theorem mapZeroEq_2 (T : AlgebraMapCarrier W) :
    toAffinePoint_7 (pointsAlgebraicClosure W g T) = g (toAffinePoint_7 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
private theorem mapZeroEq_3 (T : AlgebraMapCarrier W) :
    toAffinePoint_20 (pointsAlgebraicClosure W g T) = g (toAffinePoint_20 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
open Classical in
private theorem injectiveInProof_57 : Function.Injective (pointsAlgebraicClosure W g) :=
  Point.map_injective (W' := W) (f := (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))

end Galois

private theorem xRepIdentity_17 {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep 0 = toAffinePoint_7 Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ
  · rw [Point.xRep_some]
    rfl

theorem himageImage_2 (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) :
    NumberFieldWeierstrassCurveCondition_14 := by
  classical
  intro F _ _ W₁ W₂ hΔ₁ hValueNeZero_20 ⟨σ, L₁, L₂, α, hL₁, hL₂, hα, hmul⟩
  obtain ⟨φ, S, hS, hMem_20, hx⟩ :=
    algebraMapIdentity_238 hU hF W₁ W₂ hΔ₁ σ hL₁ hL₂ hα hmul
  have himage : ∀ g, S.image (pointsAlgebraicClosure W₁ g) = S := fun g ↦ by
    refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_)
      (Finset.card_image_of_injective S (injectiveInProof_57 W₁ g)).ge
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hNeInProof, hφ⟩ := (hS T').mp hT'
    refine (hS _).mpr ⟨fun h ↦ hNeInProof ?_, by rw [hMem_20, hφ, map_zero]⟩
    exact injectiveInProof_57 W₁ g (h.trans (map_zero _).symm)
  have hCastSuccIdentity : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (corollariesInProof_46 S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = corollariesInProof_46 S := fun g ↦ by
    rw [← imageIdentity_7 _ (pointsAlgebraicClosure W₁ g) (injectiveInProof_57 W₁ g) (mapZeroEq_2 W₁ g),
      himage]
  have hUnivGtGood_2 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (eraseInProof_2 S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = eraseInProof_2 S := fun g ↦ by
    have hW : (W₁.baseChange (AlgebraicClosure F)).map
        (g : AlgebraicClosure F →+* AlgebraicClosure F) = W₁.baseChange (AlgebraicClosure F) :=
      WeierstrassCurve.map_baseChange W₁ (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
    rw [← eraseIdentity_4 _ hW (pointsAlgebraicClosure W₁ g) (injectiveInProof_57 W₁ g) (mapZeroEq_2 W₁ g)
      (mapZeroEq_3 W₁ g), himage]
  have hcg : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      g (∑ T ∈ S, toAffinePoint_7 T) = ∑ T ∈ S, toAffinePoint_7 T := fun g ↦ by
    rw [map_sum]
    conv_rhs => rw [← himage g]
    rw [Finset.sum_image fun _ _ _ _ h ↦ injectiveInProof_57 W₁ g h]
    simp only [mapZeroEq_2]
  let Q : Polynomial (AlgebraicClosure F) :=
    C (algebraMap F _ (α⁻¹ ^ 2)) * ((X + C (algebraMap F _ (W₁.b₂ / 12)) - C (∑ T ∈ S, toAffinePoint_7 T)) *
      corollariesInProof_46 S + C (algebraMap F _ (1 / 2)) * eraseInProof_2 S) -
      C (algebraMap F _ (W₂.b₂ / 12)) * corollariesInProof_46 S
  have hEuclideanDomainIdentity_2 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Q.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = Q := fun g ↦ by
    simp only [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_X, map_C, hCastSuccIdentity,
      hUnivGtGood_2, RingHom.coe_coe, AlgEquiv.commutes, hcg]
  obtain ⟨g₀, hg₀⟩ := algebraMapEqP hCastSuccIdentity
  obtain ⟨f₀, hf₀⟩ := algebraMapEqP hEuclideanDomainIdentity_2
  refine ⟨φ, f₀, g₀, ?_, hMem_20, fun P hP ↦ ?_⟩
  · refine Set.Finite.to_subtype ((S.finite_toSet.union (Set.finite_singleton 0)).subset
      fun T hT ↦ ?_)
    by_cases h0 : T = 0
    · exact Or.inr h0
    · exact Or.inl ((hS T).mpr ⟨h0, AddMonoidHom.mem_ker.mp hT⟩)
  obtain ⟨hu, hform⟩ := hx P hP
  rcases P with _ | ⟨u, v, h⟩
  · exact (hP (map_zero φ)).elim
  have h0 : (0 : AlgebraMapCarrier W₁) ∉ S := fun h ↦ ((hS 0).mp h).1 rfl
  have hneg : ∀ T ∈ S, -T ∈ S := fun T hT ↦ by
    obtain ⟨hNeInProof, hφ⟩ := (hS T).mp hT
    exact (hS _).mpr ⟨neg_ne_zero.mpr hNeInProof, by rw [map_neg, hφ, neg_zero]⟩
  have hsum := evalEqErase S h0 hneg h hu
  rw [xRepIdentity_17 hP, Point.xRep_some, Matrix.cons_val_zero, ← eval_map_algebraMap,
    ← eval_map_algebraMap, hg₀, hf₀]
  refine ⟨evalNeZero_43 S hu, ?_⟩
  rw [hform]
  have hpx : toAffinePoint_7 (Point.some u v h : AlgebraMapCarrier W₁) = u := rfl
  simp only [Q, hpx, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, Finset.sum_sub_distrib,
    map_pow, map_inv₀, map_div₀, map_ofNat, map_one]
  linear_combination ((algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 / 2) * hsum

end Corollaries
