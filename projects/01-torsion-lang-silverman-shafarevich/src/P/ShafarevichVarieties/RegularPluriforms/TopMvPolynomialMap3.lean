import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.RegularPluriforms.MapRenameSubtypeInjective
import P.ShafarevichVarieties.RegularPluriforms.AevalIdentity
import P.ShafarevichVarieties.JacobianCriterion.Ext2
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial ProjectiveVarieties.B

theorem MvPolynomialIdealCondition.cardEqAlgebraMap {A Q Z : Type} [CommRing A] [CommRing Q] [CommRing Z] (α : A →+* Q) (β : A →+* Z) (hk : ∀ g, α g = 0 → β g = 0) :
    ∃ (B : Subring Q) (s : B →+* Z), ∀ g, ∃ h : α g ∈ B, s ⟨_, h⟩ = β g :=
  ⟨α.range, α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, fun g m => hk g (congrArg Subtype.val m)⟩, fun g => ⟨⟨g, rfl⟩,
    α.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv α.rangeRestrict_surjective) _ g⟩⟩

theorem MvPolynomialIdealCondition.detLog {E ι : Type} [Field E] [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤) {T : Set E}
    (submoduleInProof_51 : T.Finite) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (y' : ι → K), InjInjectivePadicValNatData y y' → aeval y' u ≠ 0 →
      ∃ (A : Subring E) (φ : A →+* K), T ⊆ A ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : aeval y P ∈ A, φ ⟨_, h⟩ = aeval y' P := by
  have := submoduleInProof_51.fintype
  obtain ⟨u, a, u0, ha⟩ := MvPolynomialContainsSpecialLinear.den top (Subtype.val : T → E)
  refine ⟨u, u0, fun K _ _ y' s n => ?_⟩
  obtain ⟨Y, ContainsSpecialLinearPtsCondition, rfl⟩ : ∃ Y : Option ι → E, aeval y u * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y u)⁻¹ y, mul_inv_cancel₀ u0, rfl⟩
  obtain ⟨Y', hMap_4, rfl⟩ : ∃ Y : Option ι → K, aeval y' u * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' u)⁻¹ y', mul_inv_cancel₀ n, rfl⟩
  obtain ⟨A, φ, h⟩ := MvPolynomialIdealCondition.cardEqAlgebraMap (aeval Y : _ →ₐ[ℚ] E).toRingHom (aeval Y' : _ →ₐ[ℚ] K).toRingHom (MvPolynomialContainsSpecialLinear.detLog u s ContainsSpecialLinearPtsCondition hMap_4)
  refine ⟨A, φ, fun z m => ?_, fun P => ?_⟩
  · have : aeval Y (rename some (a ⟨z, m⟩) * X none) ∈ A := (h _).1
    rwa [map_mul, aeval_rename, aeval_X, ← ha, mul_assoc, ContainsSpecialLinearPtsCondition, mul_one] at this
  · rw [← aeval_rename, ← aeval_rename]
    exact h _

theorem MvPolynomialIdealCondition.subtypeEqIdeal {E ι κ : Type} [Field E] [CharZero E] [Finite κ] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤)
    (z : κ → AlgebraicClosure E) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K L : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L]
      (f : K →+* L) (y' : ι → K), InjInjectivePadicValNatData y y' → aeval y' u ≠ 0 → ∃ (A : Subring (AlgebraicClosure E)) (ψ : A →+* L), (∀ i, z i ∈ A) ∧
        ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap E (AlgebraicClosure E) (aeval y P) ∈ A, ψ ⟨_, h⟩ = f (aeval y' P) := by
  obtain ⟨T, submoduleInProof_51, hT⟩ := LiftsIffCoeffsSubsetRangeAlgebraTheory.spec z
  obtain ⟨u, u0, h⟩ := MvPolynomialIdealCondition.detLog top submoduleInProof_51
  refine ⟨u, u0, fun K L _ _ _ _ f y' s n => ?_⟩
  obtain ⟨A, φ, a, b⟩ := h K y' s n
  obtain ⟨w, hw⟩ := hT A A.subtype A.subtype_injective (fun t m => ⟨⟨t, a m⟩, rfl⟩) L (f.comp φ)
  obtain ⟨B, ψ, c⟩ := MvPolynomialIdealCondition.cardEqAlgebraMap (eval₂Hom ((algebraMap E (AlgebraicClosure E)).comp A.subtype) z) (eval₂Hom (f.comp φ) w) hw
  refine ⟨B, ψ, fun i => ?_, fun P => ?_⟩
  · have := (c (X i)).1
    rwa [eval₂Hom_X'] at this
  · obtain ⟨m, e⟩ := b P
    have := c (C ⟨_, m⟩)
    rw [eval₂Hom_C, eval₂Hom_C] at this
    exact this.imp fun _ t => t.trans (congrArg f e)

theorem MvPolynomialIdealCondition.aevalIdentity_5 {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (v : ι → K) :
    (aeval fun a => f (v a) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom = f.comp (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom :=
  ringHom_ext' (Subsingleton.elim _ _) fun a => by simp

theorem topMvPolynomialMap_2 : IdealIdentitySummandData → MvPolynomialAlgebraicClosure_2 := by
  intro o N n d E J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw mvPolynomialInProof_10 tr differentiableOnGtEval
  obtain ⟨t, χ, t1, t2, t3Impl⟩ := o.idealIdentity_8 n p _ R' _ tr differentiableOnGtEval
  obtain ⟨T, submoduleInProof_51, hT⟩ := o.summandInProof N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) mvPolynomialInProof_10 t1 t3Impl
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := submoduleInProof_51.to_subtype
  obtain ⟨v, hvImpl⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, u0, h⟩ := MvPolynomialIdealCondition.subtypeEqIdeal (κ := Fin p ⊕ Option T) top (Sum.elim (fun a => algebraMap E _ (τ a)) fun a => a.elim v Subtype.val)
  refine ⟨u, χ, u0, fun F _ _ y' hy' n0 ⟨_, R, _, _, x₁, g1, g0Impl, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, addMembership, hP⟩ := h F (AlgebraicClosure F) (algebraMap F _) y' hy' (left_ne_zero_of_mul n0)
  obtain ⟨μ, ν, e1, e2, e3Impl, e4⟩ := ContainsSpecialLinearCondition_4.subtypeEqAeval (algebraMap E (AlgebraicClosure E)) (algebraMap F (AlgebraicClosure F)) ψ hw
    (right_ne_zero_of_mul n0) (fun a => addMembership (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, valuationEqMatrix⟩, up⟩ := (o.effectiveInProof N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 _ (algebraMap F (AlgebraicClosure F))
  have continuousLinearMapInProof := (up R₂ j g2 valuationEqMatrix).1
  have e5 : toAffinePoint ψ (toAffinePoint μ G) = toAffinePoint (algebraMap F (AlgebraicClosure F)) (ringHomBound G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have e6 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) e3Impl)
  obtain ⟨t', b1Impl, b2Impl⟩ := hT A (toAffinePoint μ G) (map ν χ) _ R₂ ψ _ (fun z m => addMembership (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) e6 (e5.symm ▸ continuousLinearMapInProof)
  have b3Impl : map ψ (map ν χ) ≠ 0 := ne_zero_iff.2 ⟨β, by
    rw [← e6, coeff_map] at hvImpl
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, addMembership (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext hvImpl)).trans (map_one ψ)))⟩
  rw [map_map, e4.trans (MvPolynomialIdealCondition.aevalIdentity_5 _ _), ← map_map] at b2Impl b3Impl
  have rangeIdentity_3 : BirationalCase.IsFunctionField (inrBound (gen (toAffinePoint (algebraMap F (AlgebraicClosure F)) (ringHomBound G y')))) (j ∘ x₁) := ⟨continuousLinearMapInProof.1.2, continuousLinearMapInProof.2⟩
  rw [((o.gen N F _ (ringHomBound G y')).2.2.2 _ _).1, (o.field N F _ _).2.1] at rangeIdentity_3
  exact ⟨fun z => b3Impl ((congrArg _ z).trans (map_zero _)), R₂, inferInstance, inferInstance, _, t', rangeIdentity_3, valuationEqMatrix.2.2.trans g0Impl, b1Impl, b2Impl⟩

end ProjectiveVarieties.D
