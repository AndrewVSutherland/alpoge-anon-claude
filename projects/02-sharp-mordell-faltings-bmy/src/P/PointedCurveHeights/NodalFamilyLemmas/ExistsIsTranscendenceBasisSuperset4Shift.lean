import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace existsIsTranscendenceBasisSuperset_4

def shift {ι K : Type} [CommRing K] (c : ι → K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  MvPolynomial.aeval fun j => MvPolynomial.X j + MvPolynomial.C (c j)

theorem shiftEqAlgHom_3 {ι K : Type} [CommRing K] (c : ι → K) :
    (shift (-c)).comp (shift c) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [shift]

theorem injectiveShift {ι K : Type} [CommRing K] (c : ι → K) :
    Function.Injective (shift c) := by
  intro a b h
  have h2 := congrArg (shift (-c)) h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, shiftEqAlgHom_3, AlgHom.id_apply,
    AlgHom.id_apply] at h2

theorem castSuccEqLast (E : Type) [Field E] (k : Subfield E) {ι : Type} (x : ι → E)
    (hx : IsTranscendenceBasis k x) (c : ι → k) :
    ∃ σ : E →+* AlgebraicClosure E, (∀ j, σ (x j) = algebraMap E _ (x j + (c j : E))) ∧
      ∀ a ∈ k, σ a = algebraMap E _ a := by
  set F := IntermediateField.adjoin k (Set.range x)
  let e := hx.1.aevalEquivField
  let g : MvPolynomial ι k →ₐ[k] FractionRing (MvPolynomial ι k) :=
    (IsScalarTower.toAlgHom k _ _).comp (shift c)
  have hg : Function.Injective g :=
    (IsFractionRing.injective (MvPolynomial ι k) _).comp (injectiveShift c)
  let τ : F →ₐ[k] E :=
    (IntermediateField.val F).comp ((e.toAlgHom.comp (IsFractionRing.liftAlgHom hg)).comp
      e.symm.toAlgHom)
  let t : F →+* AlgebraicClosure E := (algebraMap E _).comp τ.toRingHom
  let alg : Algebra F (AlgebraicClosure E) := t.toAlgebra
  have htf : @Module.IsTorsionFree F (AlgebraicClosure E) _ _ alg.toModule :=
    (@Module.isTorsionFree_iff_algebraMap_injective F _ _ _ alg _ _).2 t.injective
  have hIsTorsionFreeIdentity : Module.IsTorsionFree F E :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap F E).injective
  let L := @IsAlgClosed.lift (AlgebraicClosure E) _ _ F _ _ E _ _ _ alg hIsTorsionFreeIdentity htf
    hx.isAlgebraic_field
  have hL : ∀ y : F, L (y : E) = algebraMap E _ (τ y) := fun y => L.commutes y
  refine ⟨L.toRingHom, ?_, ?_⟩
  · intro j
    have hmem : x j ∈ F := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    have hsymm : e.symm ⟨x j, hmem⟩ =
        algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.X j) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      ext
      simp [e]
    have h1 := hL ⟨x j, hmem⟩
    simp only at h1
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1]
    congr 1
    have hτ : τ ⟨x j, hmem⟩ = (e (IsFractionRing.liftAlgHom hg (e.symm ⟨x j, hmem⟩)) : E) :=
      rfl
    rw [hτ, hsymm, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    have hSubmoduleSubfieldIdentity_2 : g.toRingHom (MvPolynomial.X j) =
        algebraMap _ _ (MvPolynomial.X j + MvPolynomial.C (c j)) := by
      simp [g, shift]
    rw [hSubmoduleSubfieldIdentity_2, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
    simp
    rfl
  · intro a ha
    have h1 := hL (algebraMap k F ⟨a, ha⟩)
    rw [AlgHom.commutes] at h1
    exact h1

end existsIsTranscendenceBasisSuperset_4

theorem existsIsTranscendenceBasisSuperset_4 : AvoidsCentersLangConditionCondition := by
  intro _ E _ _ k α hα
  classical
  obtain ⟨s, hsub, hs⟩ := exists_isTranscendenceBasis_superset (R := k) (s := ({α} : Set E))
    ((algebraicIndependent_unique_type_iff (ι := ({α} : Set E))).2 hα)
  let j0Impl : s := ⟨α, hsub rfl⟩
  choose σ hσ hk using fun n : ℕ =>
    existsIsTranscendenceBasisSuperset_4.castSuccEqLast E k (Subtype.val : s → E) hs (fun j => if j = j0Impl then (n : k) else 0)
  refine ⟨σ, ?_, hk⟩
  intro m n h
  have h2 := (hσ m j0Impl).symm.trans (h.trans (hσ n j0Impl))
  have h3 := (algebraMap E (AlgebraicClosure E)).injective h2
  simp only at h3
  have h4 := add_left_cancel h3
  exact_mod_cast h4

end Arithmetic.SmoothCurve.NodalFamilyLemmas
