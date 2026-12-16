module
public import P.VarietiesOverNumberFields.ProjBasicOpens.OpensConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev UnivAlgebraMapCondition (i : Fin 2) : Type :=
  Away submoduleMvPolynomial_5 (X i : MvPolynomial (Fin 2) ℚ)

private abbrev LocalizationSubmonoidCarrier (i : Fin 2) : Type :=
  Localization (Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))

private noncomputable abbrev specCommRingCat_2 (i : Fin 2) : ℚ →+* UnivAlgebraMapCondition i :=
  (algebraMap (submoduleMvPolynomial_5 0) (UnivAlgebraMapCondition i)).comp (algebraMap ℚ (submoduleMvPolynomial_5 0))

private noncomputable def awayMvPolynomial_2 (i j : Fin 2) : UnivAlgebraMapCondition i :=
  Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) 1 (X j) (by simpa using mvPolynomialMembership_5 j)

private noncomputable def mvPolynomialWittVector_6 (i j : Fin 2) : MvPolynomial (Fin 1) ℚ →+* UnivAlgebraMapCondition i :=
  eval₂Hom (specCommRingCat_2 i) fun _ ↦ awayMvPolynomial_2 i j

private noncomputable def mvPolynomialInProof_429 (i : Fin 2) :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  eval₂Hom C fun k ↦ if k = i then 1 else X 0

private noncomputable def mvPolynomialInProof_985 (i : Fin 2) :
    LocalizationSubmonoidCarrier i →+* MvPolynomial (Fin 1) ℚ :=
  IsLocalization.Away.lift (X i) (g := mvPolynomialInProof_429 i) (by simp [mvPolynomialInProof_429])

private lemma mvPolynomialIdentity_500 (i : Fin 2) (a : MvPolynomial (Fin 2) ℚ) :
    mvPolynomialInProof_985 i (algebraMap _ (LocalizationSubmonoidCarrier i) a) = mvPolynomialInProof_429 i a :=
  IsLocalization.Away.lift_eq _ _ _

private lemma algebraMapIdentity_310 (i : Fin 2) (c : ℚ) :
    (specCommRingCat_2 i c).val = algebraMap (MvPolynomial (Fin 2) ℚ) (LocalizationSubmonoidCarrier i) (C c) := by
  rfl

private lemma algebraMapIdentity_527 (i j : Fin 2) :
    (awayMvPolynomial_2 i j).val * algebraMap (MvPolynomial (Fin 2) ℚ) (LocalizationSubmonoidCarrier i) (X i) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (LocalizationSubmonoidCarrier i) (X j) := by
  rw [awayMvPolynomial_2, Away.val_mk, Localization.mk_eq_mk']
  convert IsLocalization.mk'_spec (LocalizationSubmonoidCarrier i) (X j : MvPolynomial (Fin 2) ℚ) _
    using 3
  simp

private lemma powEqAeval_9 {i j : Fin 2} (hij : j ≠ i) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    monomial m c = C c * X i ^ m i * X j ^ m j := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)

private lemma finsuppIdentity_79 {i j : Fin 2} (hij : j ≠ i) {n : ℕ} {m : Fin 2 →₀ ℕ}
    (h : m 0 + m 1 = n) : m i + m j = n := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h ⊢; omega)

private lemma mvPolynomialEqRingHom_3 {i j : Fin 2} (hij : j ≠ i) :
    ((mvPolynomialInProof_985 i).comp (algebraMap (UnivAlgebraMapCondition i) (LocalizationSubmonoidCarrier i))).comp (mvPolynomialWittVector_6 i j) =
      RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* MvPolynomial (Fin 1) ℚ)
      ((((mvPolynomialInProof_985 i).comp (algebraMap _ _)).comp (mvPolynomialWittVector_6 i j)).comp C)
      ((RingHom.id _).comp C)) c
  · intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h := congr(mvPolynomialInProof_985 i $(algebraMapIdentity_527 i j))
    rw [map_mul, mvPolynomialIdentity_500, mvPolynomialIdentity_500] at h
    simpa [mvPolynomialWittVector_6, mvPolynomialInProof_429, hij] using h

private lemma surjectiveInProof_44 {i j : Fin 2} (hij : j ≠ i) :
    Function.Surjective (mvPolynomialWittVector_6 i j) := by
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) x
  refine ⟨∑ m ∈ a.support, C (a.coeff m) * X 0 ^ m j, val_injective _ ?_⟩
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (LocalizationSubmonoidCarrier i) (X i ^ n)) :=
    IsLocalization.map_units (LocalizationSubmonoidCarrier i) (⟨X i ^ n, n, rfl⟩ : Submonoid.powers _)
  rw [← hunit.mul_left_inj]
  have hmkImpl : (Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 i) n a ha).val *
      algebraMap (MvPolynomial (Fin 2) ℚ) (LocalizationSubmonoidCarrier i) (X i ^ n) =
        algebraMap _ _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  rw [hmkImpl, ← HomogeneousLocalization.algebraMap_apply]
  conv_rhs => rw [← a.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdegImpl : m i + m j = n := by
    refine finsuppIdentity_79 hij ?_
    have := ha (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [powEqAeval_9 hij, ← hdegImpl, pow_add]
  simp only [map_mul, map_pow, mvPolynomialWittVector_6, eval₂Hom_C, eval₂Hom_X',
    HomogeneousLocalization.algebraMap_apply, algebraMapIdentity_310]
  rw [← algebraMapIdentity_527 i j]
  ring

private lemma isStandardSmoothOfRelative_3 (i : Fin 2) :
    (specCommRingCat_2 i).IsStandardSmoothOfRelativeDimension 1 := by
  let := (specCommRingCat_2 i).toAlgebra
  have hij : i.rev ≠ i := by fin_cases i <;> decide
  have hinj : Function.Injective (mvPolynomialWittVector_6 i i.rev) := by
    intro a b h
    have ha := RingHom.congr_fun (mvPolynomialEqRingHom_3 hij) a
    have hb := RingHom.congr_fun (mvPolynomialEqRingHom_3 hij) b
    simp only [RingHom.comp_apply, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] UnivAlgebraMapCondition i :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (mvPolynomialWittVector_6 i i.rev)
      ⟨hinj, surjectiveInProof_44 hij⟩) fun c ↦ by
        change mvPolynomialWittVector_6 i i.rev (C c) = specCommRingCat_2 i c
        rw [mvPolynomialWittVector_6, eval₂Hom_C]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

private lemma topIdentity_83 : ⨆ i, opensInProof_2 i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro x hx
  have h0 : x.coeff 0 = 0 := by
    have h : homogeneousComponent 0 x = 0 := by
      have h' := (HomogeneousIdeal.mem_irrelevant_iff submoduleMvPolynomial_5 x).mp hx
      rw [GradedRing.proj_apply] at h'
      rw [← decomposition.decompose'_apply]
      exact h'
    rwa [homogeneousComponent_zero, C_eq_zero] at h
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hm) h0
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨k, Set.mem_univ _, hk⟩

theorem unfoldIsZariskiLocalAtSource : SmoothOfRelativeDimensionScheme := by
  unfold SmoothOfRelativeDimensionScheme schemeSpec
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 1) := hloc.1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1) _
    topIdentity_83]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{0} 1)
    (Proj.basicOpenIsoSpec submoduleMvPolynomial_5 (X i) (mvPolynomialMembership_5 i) one_pos).inv,
    ← Category.assoc, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero,
    ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (isStandardSmoothOfRelative_3 i)

end Arithmetic.V.SchemeSetting
