import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

section Transport

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E]

omit [IrreducibleSubmoduleCondition k E] in
private theorem injectiveIdentity_16 (Q : PlaceImpl k E) (σ : E ≃ₐ[F] E) :
    (Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv (k := k) σ)).finitePlaceEqFinrank F = Q.finitePlaceEqFinrank F := by
  apply PlaceImpl.pEqQ
  ext a
  simp [PlaceImpl.finitePlaceEqFinrank, PlaceImpl.injectiveIdentity_2, CommAlgebraMapNeTopData.toRingEquivRingEquiv, ValuationSubring.mem_comap]

omit [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] in
private theorem injectiveIdentity_11 (Q : PlaceImpl k E) (σ : E ≃ₐ[F] E) :
    (Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv (k := k) σ.symm)).injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) = Q := by
  apply PlaceImpl.pEqQ
  ext a
  simp [PlaceImpl.injectiveIdentity_2, CommAlgebraMapNeTopData.toRingEquivRingEquiv, ValuationSubring.mem_comap]

omit [Algebra k F] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] in
private theorem cardGt_6 (hM : PlaceValuationIdentityCondition_2) (Q : PlaceImpl k E) {ι : Type} (s : Finset ι) (g : ι → E)
    (hg : ∀ i ∈ s, g i ≠ 0) : Q.valuationIdentity (∏ i ∈ s, g i) = ∑ i ∈ s, Q.valuationIdentity (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Q.valuationIdentityIffExp hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k E Q _ _ (hg j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

end Transport

theorem notExistsPlace : PlaceConditionCondition_6 := by
  intro hclosedInProof discrInProof_3 transportInProof hTr valuationCondition_92 hM hA _ hMem k F E _ _ _ _ _ _ _ _ _ _ _ Q Q' hQ
  by_contra hNeInProof
  simp only [not_exists] at hNeInProof
  let fixedFieldMemIcc : Finset (PlaceImpl k E) :=
    Finset.univ.image fun σ : E ≃ₐ[F] E => Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ)
  have hmem : ∀ σ : E ≃ₐ[F] E, Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) ∈ fixedFieldMemIcc :=
    fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  have hbelow : ∀ R ∈ fixedFieldMemIcc, R.finitePlaceEqFinrank F = Q.finitePlaceEqFinrank F := by
    intro R hR
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hR
    exact injectiveIdentity_16 Q σ
  have hByIdentity_572 : Q' ∉ fixedFieldMemIcc := by
    intro h
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp h
    exact hNeInProof σ hσ
  obtain ⟨S, hS, -⟩ := hclosedInProof k F E (Q.finitePlaceEqFinrank F)
  obtain ⟨f, hf⟩ := transportInProof k E S (fun R => if R ∈ fixedFieldMemIcc then 1 else 0) (fun _ => 1)
  have hSubIdentity_47 : ∀ R ∈ fixedFieldMemIcc, R.oneLeFinrank 1 (f - 1) := fun R hR => by
    simpa [hR] using hf R ((hS R).1 (hbelow R hR))
  have hTransport_2 : Q'.oneLeFinrank 1 f := by simpa [hByIdentity_572] using hf Q' ((hS Q').1 hQ.symm)
  have hHRIdentity_3 : ∀ R, R.finitePlaceEqFinrank F = Q.finitePlaceEqFinrank F → R ∉ fixedFieldMemIcc → R.oneLeFinrank 1 f := fun R hR hR' => by
    simpa [hR'] using hf R ((hS R).1 hR)
  have rEqZero : f ≠ 0 := by
    intro h0
    rcases hSubIdentity_47 _ (hmem 1) with h | h
    · rw [h0] at h
      norm_num at h
    · rw [h0, zero_sub, PlaceImpl.valuationIdentityIdentity_6 _ hM, PlaceImpl.valuationIdentityIffExp _ hM] at h
      omega
  have hR1 : ∀ R : PlaceImpl k E, R.oneLeFinrank 0 (1 : E) := fun R => Or.inr (by rw [R.valuationIdentityIffExp hM])
  have hValuationIdentityIdentity_37 : ∀ R ∈ fixedFieldMemIcc, R.valuationIdentity f = 0 := by
    intro R hR
    have h0 : R.oneLeFinrank 0 f := by
      have := hA k E R 0 _ _ (R.leTransInProof (by norm_num) (hSubIdentity_47 R hR)) (hR1 R)
      rwa [sub_add_cancel] at this
    have h0Impl : 0 ≤ R.valuationIdentity f := h0.resolve_left rEqZero
    by_contra hne0
    have h1 : R.oneLeFinrank 1 f := Or.inr (by omega)
    have h2 := R.subEqAddNeg hM hA h1 (hSubIdentity_47 R hR)
    rw [sub_sub_cancel] at h2
    rcases h2 with h | h
    · exact one_ne_zero h
    · rw [R.valuationIdentityIffExp hM] at h
      omega
  have hContradiction_4 : ∀ R : PlaceImpl k E, R.finitePlaceEqFinrank F = Q.finitePlaceEqFinrank F → 0 ≤ R.valuationIdentity f := by
    intro R hR
    by_cases hElimGtFlag : R ∈ fixedFieldMemIcc
    · rw [hValuationIdentityIdentity_37 R hElimGtFlag]
    · have := (hHRIdentity_3 R hR hElimGtFlag).resolve_left rEqZero
      omega
  have inlInr : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr rEqZero
  obtain ⟨S', hS', hPN⟩ := valuationCondition_92 k F E (Q.finitePlaceEqFinrank F) f rEqZero
  have hPosOfMulPosRightIdentity : 1 ≤ (Q.finitePlaceEqFinrank F).valuationIdentity (Algebra.norm F f) := by
    rw [hPN]
    calc (1 : ℤ) ≤ Q'.valuationIdentity f := hTransport_2.resolve_left rEqZero
      _ ≤ ∑ R ∈ S', R.valuationIdentity f :=
        Finset.single_le_sum (f := fun R => R.valuationIdentity f) (fun R hR => hContradiction_4 R ((hS' R).2 hR))
          ((hS' Q').1 hQ.symm)
  have polynomialCondition_12 : Q.valuationIdentity (algebraMap F E (Algebra.norm F f)) = 0 := by
    rw [Algebra.norm_eq_prod_automorphisms, cardGt_6 hM Q _ _ fun σ _ => (map_ne_zero σ).mpr rEqZero]
    apply Finset.sum_eq_zero
    intro σ _
    have h := (hTr k E E (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) (Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ.symm)) f).1
    rw [injectiveIdentity_11] at h
    have hσ : (CommAlgebraMapNeTopData.toRingEquivRingEquiv (k := k) σ).σ f = σ f := rfl
    rw [hσ] at h
    rw [h]
    exact hValuationIdentityIdentity_37 _ (hmem σ.symm)
  have isDedekindDomainHeightOneSpectrum_8 : Q.hasDerivAtEqEta F ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ (Q.finitePlaceEqFinrank F).R := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact (Q.finitePlaceEqFinrank F).ne_top (eq_top_iff.mpr fun a _ => h a)
    have hPa : ¬ (Q.finitePlaceEqFinrank F).oneLeFinrank 0 a := fun h => ha ((hMem k F _ a).2 h)
    have ha0 : a ≠ 0 := fun h => hPa (Or.inl h)
    have hQa : ¬ Q.oneLeFinrank 0 (algebraMap F E a) :=
      fun h => ha (ValuationSubring.mem_comap.mpr ((hMem k E Q _).2 h))
    have h2 := discrInProof_3 k F E Q a ha0
    rw [h0] at h2
    exact hQa (Or.inr (by simp at h2; omega))
  rw [discrInProof_3 k F E Q _ inlInr] at polynomialCondition_12
  have h1 : (1 : ℤ) ≤ Q.hasDerivAtEqEta F := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr isDedekindDomainHeightOneSpectrum_8
  nlinarith

end Arithmetic.FunctionFieldCurves
