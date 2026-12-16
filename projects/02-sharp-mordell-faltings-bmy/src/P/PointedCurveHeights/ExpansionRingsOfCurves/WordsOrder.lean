import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace wordsOrder
theorem faithfulSMulInProof {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K) :
    FaithfulSMul A K :=
  (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective

end wordsOrder

theorem wordsOrder : GenusConditionCondition_13 := by
  classical
  intro b sd va F _ _ C x j I hj hI hradImpl
  obtain ⟨-, -, hgen, -⟩ := b.words' F C
  have ht : ∃ t, (j t).order = 1 := hj.1
  obtain ⟨y0Impl, hDimensionField_4, hDimensionField_3⟩ := b.dimensionInProof_3 F C.field C.genus j hgen ht
  set n : ℕ := (-(j y0Impl).order).toNat with hn
  have hordImpl : (j y0Impl).order = -(n : ℤ) := by omega
  have hn0Impl : 0 < n := by omega
  obtain ⟨htrImpl, hfin, hclImpl⟩ := sd F C.field C.genus j hgen ht y0Impl n hDimensionField_4 hordImpl hn0Impl
  have hfd : FiniteDimensional (IntermediateField.adjoin F {y0Impl}) C.field :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, hopenInProof, hden, -⟩ := b.closure F C.field y0Impl htrImpl hfd
  set A := integralClosure (Algebra.adjoin F {y0Impl}) C.field with hAEqAdd
  have hA : ∀ f, f ∈ A ↔ Field.ValuationSubringAlgebraMapCondition j f := fun f => hclImpl f
  have : IsDedekindDomain A := hopenInProof
  have : FaithfulSMul A C.field := wordsOrder.faithfulSMulInProof A
  have hfr : IsFractionRing A C.field := by
    refine IsFractionRing.of_field (R := A) (K := C.field) (surj := fun z => ?_)
    obtain ⟨c, hc, hc0, hcz⟩ := hden z
    have hCNotMemAdjoin : c ∈ A := isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {y0Impl}))
    refine ⟨⟨c * z, hcz⟩, ⟨c, hCNotMemAdjoin⟩, ?_⟩
    change z = c * z / c
    field_simp
  have hframesInProof := (b.haveIPrime F C.field C.genus j hgen ht).1
  have hInjectiveEqToRingHom : Function.Injective j := j.toRingHom.injective
  have hFinrankEqMemRange : ∀ s : A, j s.1 ∈ regularOff j := fun s => (hframesInProof _).2 ⟨s.1, (hA _).1 s.2, rfl⟩
  let φ : A →+* regularOff j :=
    { toFun := fun s => ⟨j s.1, hFinrankEqMemRange s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s s' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun s s' => Subtype.ext (by simp) }
  have hφ : ∀ s : A, (φ s).1 = j s.1 := fun s => rfl
  have hsurj : ∀ f (a : regularOff j), j f = a.1 → ∃ s : A, s.1 = f ∧ φ s = a := by
    intro f a h
    obtain ⟨f', hf', hAIdentity_3⟩ := (hframesInProof a.1).1 a.2
    have : f' = f := hInjectiveEqToRingHom (hAIdentity_3.trans h.symm)
    subst this
    exact ⟨⟨f', (hA _).2 hf'⟩, rfl, Subtype.ext hAIdentity_3⟩
  set J : Ideal A := I.comap φ with hJdef
  have hJ0Impl : J ≠ ⊥ := by
    intro hJImpl
    apply hI
    rw [Submodule.eq_bot_iff] at hJImpl ⊢
    intro a ha
    obtain ⟨f, hf, hfaImpl⟩ := (hframesInProof a.1).1 a.2
    obtain ⟨s, hs, hsa⟩ := hsurj f a hfaImpl
    have : s ∈ J := by rw [hJdef, Ideal.mem_comap, hsa]; exact ha
    rw [hJImpl s this, map_zero] at hsa
    exact hsa.symm
  have hIsRadicalEqBy : J.IsRadical := by
    intro s ⟨m, hm⟩
    rw [hJdef, Ideal.mem_comap] at hm ⊢
    exact hradImpl ⟨m, by simpa [map_pow] using hm⟩
  have hJmem : ∀ s : A, s ∈ J ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum A, J ≤ v.asIdeal → s ∈ v.asIdeal := by
    intro s
    refine ⟨fun hs v hvImpl => hvImpl hs, fun H => hIsRadicalEqBy ?_⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hJpImpl, hp⟩
    have hp0 : p ≠ ⊥ := fun e => hJ0Impl (le_bot_iff.1 (e ▸ hJpImpl))
    exact H ⟨p, hp, hp0⟩ hJpImpl
  have hTfin : {v : IsDedekindDomain.HeightOneSpectrum A | J ≤ v.asIdeal}.Finite := by
    have := Ideal.finite_factors hJ0Impl
    simpa only [Ideal.dvd_iff_le] using this
  let W : IsDedekindDomain.HeightOneSpectrum A → ValuationSubring C.field :=
    fun v => (v.valuation C.field).valuationSubring
  have hAMembership : ∀ v s, (s : A).1 ∈ W v := fun v s => v.valuation_le_one (K := C.field) s
  have hoverImpl : ∀ v, Over F (W v) := fun v c => by
    have : algebraMap F C.field c ∈ A := (hA _).2 (fun P hP _ => hP c)
    exact hAMembership v ⟨_, this⟩
  have hlt : ∀ v (f : C.field), (W v).valuation f < 1 ↔ v.valuation C.field f < 1 := fun v f =>
    ((Valuation.isEquiv_valuation_valuationSubring (v.valuation C.field)).lt_one_iff_lt_one).symm
  have hWNeTop : ∀ v, W v ≠ ⊤ := by
    intro v hvImpl
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have h1 : v.valuation C.field s.1 < 1 := (v.valuation_lt_one_iff_mem (K := C.field) s).2 hs
    have hs0Impl : s.1 ≠ 0 := fun e => hs0 (Subtype.ext e)
    have h2 : s.1⁻¹ ∈ W v := hvImpl ▸ ValuationSubring.mem_top _
    rw [Valuation.val_lt_one_iff _ hs0Impl] at h1
    exact absurd h2 (not_le.2 h1)
  obtain ⟨-, e, he⟩ := b.dimensionInProof_2 F C
  let z : IsDedekindDomain.HeightOneSpectrum A → C.X := fun v => e.symm ⟨W v, hoverImpl v⟩
  have hloc : ∀ v, (W v).toSubring = localRing (z v) := by
    intro v
    have := (he (z v)).1
    simp only [z, Equiv.apply_symm_apply] at this
    exact this
  have hvan : ∀ v f, VanishesAt (z v) f ↔ v.valuation C.field f < 1 := fun v f =>
    ((va F C (z v) (W v) (hloc v)).1 f).trans (hlt v f)
  have hclosed : ∀ v, IsClosed {z v} := fun v => (va F C (z v) (W v) (hloc v)).2.1.2 (hWNeTop v)
  have hNeInProof : ∀ v, z v ≠ x.valuationLtOne_4 := by
    intro v hvImpl
    have h1 : y0Impl ∈ localRing (z v) := by
      rw [← hloc v]
      exact hAMembership v ⟨y0Impl, (hA _).2 hDimensionField_4⟩
    rw [hvImpl, ← hj.2] at h1
    omega
  have hfinalImpl : ∀ f (a : regularOff j), j f = a.1 →
      (a ∈ I ↔ ∀ y ∈ hTfin.toFinset.image z, VanishesAt y f) := by
    intro f a h
    obtain ⟨s, hsfImpl, hsa⟩ := hsurj f a h
    have key : a ∈ I ↔ s ∈ J := by rw [hJdef, Ideal.mem_comap, hsa]
    rw [key, hJmem, Finset.forall_mem_image]
    refine forall_congr' fun v => ?_
    rw [Set.Finite.mem_toFinset, hvan, ← hsfImpl]
    exact imp_congr_right fun _ => (v.valuation_lt_one_iff_mem (K := C.field) s).symm
  refine ⟨hTfin.toFinset.image z, ?_, ?_, hfinalImpl⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hclosed v
  · intro hx
    obtain ⟨v, -, hvImpl⟩ := Finset.mem_image.1 hx
    exact hNeInProof v hvImpl

end Arithmetic.SmoothCurve
