import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial

namespace pointsCondition_7

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem mvPolynomialIffPowerSeries {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (x : K) : aeval x f = 0 ↔ ∃ j, x = β j := by
  rw [aeval_def, eval₂_eq_eval_map, h, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem cardLeFactorial {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (σ : K ≃ₐ[F] K) (i : Fin d) :
    ∃ j, σ (β i) = β j := by
  rw [← mvPolynomialIffPowerSeries h, aeval_algHom_apply, (mvPolynomialIffPowerSeries h _).2 ⟨i, rfl⟩, map_zero]

theorem finrankBound_9 [FiniteDimensional F K] [IsGalois F K] {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) : finrank F K ≤ d ^ d := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  let φ : (K ≃ₐ[F] K) → (Fin d → Fin d) := fun σ i => (cardLeFactorial h σ i).choose
  have hφ : ∀ σ i, σ (β i) = β (φ σ i) := fun σ i => (cardLeFactorial h σ i).choose_spec
  have hadj : Algebra.adjoin F (Set.range β) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, htop, IntermediateField.top_toSubalgebra]
  have hinj : Function.Injective φ := by
    intro σ τ hστ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj
    rintro _ ⟨i, rfl⟩
    change σ (β i) = τ (β i)
    rw [hφ, hφ, hστ]
  calc Nat.card (K ≃ₐ[F] K) ≤ Nat.card (Fin d → Fin d) := Nat.card_le_card_of_injective φ hinj
    _ = d ^ d := by simp


section
variable [NumberField F] [NumberField K]

theorem finitePlaceInclusion (sumsImpl : NumberFieldFinitePlaceCondition) (good : NumberFieldInjectiveCondition_9) {d : ℕ} {f : F[X]} {β : Fin d → K}
    (hNeInProof : f ≠ 0) (hIs : AlgebraMapLeadingCoeffCondition f β) (hinj : Function.Injective β) :
    finitePlace β ⊆ aevalEqZero_3 K {w : FinitePlace F | ¬ MvPolynomialSubtypeCondition f w} := by
  intro v hvImpl
  obtain ⟨i, j, a, b, hij, hlt⟩ := hvImpl
  by_contra hvSImpl
  have hvu : v ∈ aevalEqZero_3 K (Set.univ : Set (FinitePlace F)) := by
    rw [(sumsImpl.2.2.1 F K).1]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hMem_25 : MvPolynomialSubtypeCondition f w := by
    by_contra hg
    exact hvSImpl ⟨w, hg, hw⟩
  obtain ⟨c, e, hc, hce⟩ := (good F K d f β hNeInProof hIs hinj).2 w hMem_25
  have hv' : v ∈ aevalEqZero_3 K {w} := ⟨w, rfl, hw⟩
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have key : ∀ k l, k ≠ l → v (β k - β l) = v (algebraMap F K c) := by
    intro k l existsDenCast
    have h1 := (hce v hv' k).2 l existsDenCast
    rw [← div_mul_cancel₀ (β k - β l) hc', map_mul, h1, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.2 (apply_nonneg v _))
  · rw [key i j hij, key a b hab] at hlt
    exact lt_irrefl _ hlt

theorem formallyUnramifiedLocalization (good : NumberFieldInjectiveCondition_9) (valuationIdentity_20 : NumberFieldIsGaloisCondition_40) [IsGalois F K] {d : ℕ}
    {f : F[X]} {β : Fin d → K} (hNeInProof : f ≠ 0) (hIs : AlgebraMapLeadingCoeffCondition f β) (hinj : Function.Injective β)
    (hmapImpl : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) (w : FinitePlace F)
    (hw : w ∉ {w : FinitePlace F | ¬ MvPolynomialSubtypeCondition f w}) :
    Algebra.IsUnramifiedIn (𝓞 K) w.maximalIdeal.asIdeal := by
  have hMem_25 : MvPolynomialSubtypeCondition f w := not_not.mp hw
  obtain ⟨a, b, ha, hab⟩ := (good F K d f β hNeInProof hIs hinj).2 w hMem_25
  have ha' : algebraMap F K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  let γ : Fin d → K := fun i => (β i - algebraMap F K b) / algebraMap F K a
  have hβ : ∀ i, β i = algebraMap F K a * γ i + algebraMap F K b := by
    intro i
    simp only [γ]
    rw [mul_div_cancel₀ _ ha', sub_add_cancel]
  apply valuationIdentity_20 F K d γ w
  · rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hβ i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
  · intro σ i
    obtain ⟨j, hj⟩ := cardLeFactorial hmapImpl σ i
    exact ⟨j, by simp only [γ, map_div₀, map_sub, AlgEquiv.commutes, hj]⟩
  · intro v hvImpl i
    refine ⟨(hab v hvImpl i).1, fun j hij => ?_⟩
    have := (hab v hvImpl i).2 j hij
    rwa [show γ i - γ j = (β i - β j) / algebraMap F K a by simp only [γ]; ring]

end

theorem finrankLeFinitePlace (sumsImpl : NumberFieldFinitePlaceCondition) (elimInProof_3 : NumberFieldIsGaloisCondition_22) (good : NumberFieldInjectiveCondition_9)
    (valuationIdentity_20 : NumberFieldIsGaloisCondition_40) {d r : ℕ} {ε B' : ℝ} (hε : 0 < ε)
    (hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ r * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        diffHeight y ≤ (1 + ε) * (primeSum (finitePlace y) + Real.log |(NumberField.discr L : ℝ)|) + B')
    [NumberField F] [NumberField K] [IsGalois F K] (hF : finrank ℚ F ≤ r) (f : F[X])
    (β : Fin d → K) (hinj : Function.Injective β)
    (hmapImpl : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) :
    diffHeight β / finrank F K ≤ (1 + ε) * (primeSum {w : FinitePlace F | ¬ MvPolynomialSubtypeCondition f w} +
      Real.log |(NumberField.discr F : ℝ)|) + ((1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have hmonImpl : f.Monic := by
    rw [← monic_map_iff (f := algebraMap F K), hmapImpl]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hNeInProof : f ≠ 0 := hmonImpl.ne_zero
  have hIs : AlgebraMapLeadingCoeffCondition f β := by
    unfold AlgebraMapLeadingCoeffCondition
    rw [hmonImpl.leadingCoeff, map_one, C_1, one_mul, hmapImpl]
  obtain ⟨hfin, -⟩ := good F K d f β hNeInProof hIs hinj
  have hdegImpl := finrankBound_9 hmapImpl htop
  have htower : finrank ℚ K = finrank ℚ F * finrank F K := (Module.finrank_mul_finrank ℚ F K).symm
  have h1 := hB' K (by rw [htower]; exact Nat.mul_le_mul hF hdegImpl) β hinj
  have h2 : primeSum (finitePlace β) ≤ primeSum (aevalEqZero_3 K {w : FinitePlace F | ¬ MvPolynomialSubtypeCondition f w}) :=
    (sumsImpl.1 K _ _).2 ((sumsImpl.2.2.1 F K).2.1 _ hfin) (finitePlaceInclusion sumsImpl good hNeInProof hIs hinj)
  have h3 := elimInProof_3 F K _ hfin (fun w hw => formallyUnramifiedLocalization good valuationIdentity_20 hNeInProof hIs hinj hmapImpl htop w hw)
  have hn1 : 1 ≤ finrank F K := Module.finrank_pos
  have hn' : (1 : ℝ) ≤ finrank F K := by exact_mod_cast hn1
  have hLogLeAdd_2 : 0 ≤ Real.log (finrank F K) := Real.log_nonneg hn'
  have hLogEqBy_5 : Real.log (finrank F K) ≤ Real.log ((d : ℝ) ^ d) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hdegImpl)
  have hLinearIndependentGt : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hF
  have hq : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by rw [htower]; push_cast; ring
  rw [hq] at h3
  rw [div_le_iff₀ (by linarith)]
  have e1 : (finrank ℚ F : ℝ) * Real.log (finrank F K) ≤ r * Real.log ((d : ℝ) ^ d) :=
    mul_le_mul hLinearIndependentGt hLogEqBy_5 hLogLeAdd_2 (by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (1 + ε) * finrank F K)
  have e3Impl : |B'| ≤ |B'| * finrank F K := le_mul_of_one_le_right (abs_nonneg _) hn'
  have e4 := le_abs_self B'
  have e5 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have e6 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

end pointsCondition_7

theorem pointsCondition_7 : PointsCondition_5 := by
  intro fIdentity hmonicInProof himageInProof hgood hIsUnramifiedInEqBy hsmoothInProof_2 d r ε hε
  obtain ⟨B', hB'⟩ := hsmoothInProof_2 d (r * d ^ d) ε hε
  refine ⟨(1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|, ?_⟩
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have hprodImpl : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact hprodImpl.ne_zero hf.symm
  have oneLeExpExp : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (oneLeExpExp ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have hInjectiveEqSubtype_4 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have hCDistinct : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [hCDistinct]; exact separable_prod_X_sub_C_iff.2 hInjectiveEqSubtype_4))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← oneLeExpExp]
  have hmainImpl := pointsCondition_7.finrankLeFinitePlace hmonicInProof himageInProof hgood hIsUnramifiedInEqBy hε hB' hF f β hInjectiveEqSubtype_4 hCDistinct htop
  have hh : diffHeight α = finrank K E * diffHeight β := by
    unfold diffHeight
    rw [← fIdentity K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  exact hmainImpl

end Arithmetic.MilnorWood.CoversAndRothBounds
