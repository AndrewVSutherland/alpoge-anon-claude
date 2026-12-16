import P.CurvesOverFunctionFields.HeightDuality.RangeEqTop

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal

theorem liftEqEval : LiftConeConditionCondition := by
  intro M σ _
  refine ⟨⟨FractionRing (MvPolynomial σ M), inferInstance, inferInstance,
    algebraMap (MvPolynomial σ M) _ ∘ .X, (MvPolynomial.algebraicIndependent_X σ M).map'
      (f := IsScalarTower.toAlgHom M _ _) (IsFractionRing.injective _ _), eq_top_iff.2 fun z _ => ?_⟩, ?_⟩
  · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ M) z
    refine (mem_adjoin_range_iff _ _ _).2 ⟨a, b, ?_⟩
    simp only [MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_X_left_apply]
  intro E _ _ W W' h h'
  have key : ∀ W : σ → E, GeneralPositionImpl M W → ∃ e : FractionRing (MvPolynomial σ M) ≃ₐ[M] E,
      ∀ p, e (algebraMap (MvPolynomial σ M) _ (.X p)) = W p := fun W h =>
    ⟨h.free.aevalEquivField.trans ((equivOfEq h.top).trans topEquiv), fun p =>
      (h.free.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)⟩
  obtain ⟨e, he⟩ := key W h
  obtain ⟨e', heImpl⟩ := key W' h'
  exact ⟨e.symm.trans e', fun p => by rw [← he, ← heImpl]; simp⟩

theorem algebraMapFree : ArithmeticConditionCondition_15 := by
  intro hL F M E _ _ _ _ _ _ _ ι m W a A j hW hy i hi
  classical
  let δ : Fin m × ι → M := fun p => if p = (j, i) then 1 else 0
  obtain ⟨τ, hτ⟩ := (hL M _).2 E W (fun p => W p + algebraMap M E (δ p)) hW ⟨by
    simpa using hW.free.polynomial_aeval_of_transcendental (f := fun p => .X + .C (δ p))
      fun p => Polynomial.transcendental _ (by simp) (by simp), by
    rw [eq_top_iff, ← hW.top, adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    simpa using sub_mem (subset_adjoin M (range fun p => W p + algebraMap M E (δ p)) ⟨p, rfl⟩)
      (IntermediateField.algebraMap_mem _ (δ p))⟩
  have hYIdentity_3 : ∀ j', τ (mvPolynomialEqAeval W a A (.inr j')) = mvPolynomialEqAeval W a A (.inr j') + if j' = j then algebraMap M E (a i) else 0 :=
    fun j' => by
      simp only [mvPolynomialEqAeval, Sum.elim_inr, map_sum, map_mul, hτ, AlgEquiv.commutes, add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases h : j' = j
      · simp [δ, h, apply_ite, hi]
      · simp [δ, h]
  have h1 : IsAlgebraic (adjoin F (mvPolynomialEqAeval W a A '' {.inr j}ᶜ)) (τ (mvPolynomialEqAeval W a A (.inr j))) := by
    refine isAlgebraicInProof_31 (fun c => isAlgebraicInProof_5 (IntermediateField.algebraMap_mem _ c)) ?_
      (isAlgebraicAdjoin_6 ((τ : E →ₐ[M] E).restrictScalars F) hy)
    rintro _ ⟨_, ⟨p | j', hp, rfl⟩, rfl⟩
    · refine isAlgebraicInProof_5 ?_
      change τ (W p) ∈ _
      rw [hτ]
      refine add_mem (subset_adjoin _ _ ⟨.inl p, hp, rfl⟩) ?_
      by_cases h : p = (j, i) <;> simp [δ, h]
    · refine isAlgebraicInProof_5 ?_
      change τ _ ∈ _
      rw [hYIdentity_3, if_neg (by simpa using hp), add_zero]
      exact subset_adjoin _ _ ⟨_, hp, rfl⟩
  simpa [hYIdentity_3] using h1.sub hy

theorem baseInProof_9 : subringWittVector := by
  intro hE hR hS F M E _ _ _ _ _ _ _ m x W A hx hW hA
  refine algebraicIndependent_of_finite_type' (RingHom.injective _) fun t _ _ j hj h => ?_
  rw [← isAlgebraic_adjoin_iff, isAlgebraicIff_5] at h
  have h1 := hS F M E M m W id A j hW (isAlgebraicAdjoin_3 (by
    rintro _ (⟨p, rfl⟩ | ⟨j', hj', rfl⟩)
    · exact ⟨.inl p, by simp, rfl⟩
    · exact ⟨.inr j', fun e => hj (Sum.inr_injective e ▸ hj'), rfl⟩) h)
  refine absurd (hE _ E _ _ _ (fun j' : {j' // j' ≠ j} => mvPolynomialEqAeval W id A (.inr j')) (hR F M E _ _ x W hx hW).free
    fun i => ?_) (not_le.2 (Fintype.card_subtype_lt (x := j) (by simp)))
  rw [isAlgebraicIff_5]
  refine isAlgebraicAdjoin_3 (S := mvPolynomialEqAeval W id A '' {.inr j}ᶜ) ?_ (isAlgebraicInProof_31
    (fun c => isAlgebraicInProof_5 (IntermediateField.algebraMap_mem _ c)) ?_
      (isAlgebraicAdjoin_6 (IsScalarTower.toAlgHom F M E) ((hA j).1 (x i))))
  · rintro _ ⟨p | j', hp, rfl⟩
    · exact .inl ⟨p, rfl⟩
    · exact .inr ⟨⟨j', by simpa using hp⟩, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact h1 c hc

theorem isSymmInProof_10 : LiftCondition_81 := by
  intro hL F M E _ _ _ _ _ _ _ ι m W a A σ hW
  let e := σ.prodCongr (Equiv.refl ι)
  obtain ⟨τ, hτ⟩ := (hL M _).2 E W (W ∘ e) hW ⟨hW.free.comp _ e.injective, by
    rw [e.surjective.range_comp, hW.top]⟩
  have h1 : τ ∘ mvPolynomialEqAeval W a (A ∘ σ) = mvPolynomialEqAeval W a A ∘ e.sumCongr σ := by
    funext p
    cases p <;> simp [mvPolynomialEqAeval, hτ, e]
  have h2 : adjoin F (range (mvPolynomialEqAeval W a A)) =
      (adjoin F (range (mvPolynomialEqAeval W a (A ∘ σ)))).map (τ.restrictScalars F : E →ₐ[F] E) := by
    rw [adjoin_map, ← (e.sumCongr σ).surjective.range_comp, ← h1, range_comp]
    rfl
  rw [asIdealEqP, asIdealEqP, h2]
  exact Algebra.finrank_eq_of_equiv_equiv (intermediateFieldMap (τ.restrictScalars F) _).toRingEquiv
    τ.toRingEquiv rfl

theorem inlSucc : RegularConditionCardCarrierCondition_5 := by
  intro hG hO F M E _ _ _ _ _ _ _ r x W A v hx hp hvImpl
  let g : Fin r × M → Fin (r + 1) × M ⊕ Fin (r + 1) := fun p => .inl (p.1.succ, p.2)
  let h : Fin r → Fin (r + 1) × M ⊕ Fin (r + 1) := fun j => .inr j.succ
  have hw := algebraicIndependentAdjoin hp (range g ∪ range h) (fun i => .inl (0, i)) (fun i j e => by simpa using e)
    (by simp [g, h, Fin.succ_ne_zero])
  rw [image_union, ← range_comp _ h] at hw
  refine hG _ E M (algebraMap M E) _ (A 0) v hw (hO F M E r x _ _ hx
    (algebraicIndependentAdjoin hp _ h (fun i j e => by simpa [h] using e) (by simp [g, h])) fun j => sum_mem fun i _ =>
      mul_mem (subset_adjoin _ _ ⟨_, ⟨(j, i), rfl⟩, rfl⟩) (IntermediateField.algebraMap_mem _ _)) (hvImpl.mapZeroEqComm ?_)
  rintro _ ⟨c, rfl⟩
  refine ⟨⟨c, adjoin.mono F _ _ ?_ ((adjoinIff_2 _ _ _).1 c.2)⟩, rfl⟩
  rintro _ ((⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩)
  · exact ⟨_, by simp [g], rfl⟩
  · exact ⟨_, by simp [h, Fin.succ_ne_zero], rfl⟩
  · exact ⟨.inl (0, i), by simp, rfl⟩

end Arithmetic.ModuliHeights.HeightDuality
