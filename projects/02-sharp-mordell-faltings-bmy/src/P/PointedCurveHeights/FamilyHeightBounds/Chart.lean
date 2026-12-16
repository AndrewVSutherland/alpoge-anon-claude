import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



namespace sIdentityPts

open Polynomial IntermediateField

def specIdentity {F : Type} [Field F] (σ : F →+* ℂ) : Set ℂ :=
  {z | ∀ p : F[X], p.eval₂ σ z = 0 → p = 0}

theorem measurableSetSpecIdentity {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) :
    MeasurableSet (specIdentity σ) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable F[X] := Polynomial.toFinsupp_injective.countable
  have h : (specIdentity σ)ᶜ = ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    ext z
    simp only [specIdentity, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
      IsRoot.def, eval_map]
    constructor
    · rintro ⟨p, hp, hNeInProof⟩
      exact ⟨⟨p, hNeInProof⟩, hp⟩
    · rintro ⟨⟨p, hNeInProof⟩, hp⟩
      exact ⟨p, hp, hNeInProof⟩
  rw [← compl_compl (specIdentity σ), h]
  refine MeasurableSet.compl (Set.Countable.measurableSet ?_)
  refine Set.countable_iUnion fun p => (Polynomial.finite_setOfPred_isRoot ?_).countable
  exact (Polynomial.map_ne_zero_iff σ.injective).2 p.2

theorem specIdentityMembership {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ}
    (χ : EmbeddingInProof K σ) {t : K} (ht : Transcendental F t) : χ.1 t ∈ specIdentity σ := by
  intro p hp
  by_contra hNeInProof
  apply ht
  refine ⟨p, hNeInProof, ?_⟩
  have h : χ.1 (aeval t p) = p.eval₂ σ (χ.1 t) := by
    rw [aeval_def, hom_eval₂, χ.2]
  rw [hp] at h
  exact (injective_iff_map_eq_zero χ.1).1 χ.1.injective _ h

theorem intermediateFieldRingHomEq {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {t y : K}
    (intermediateFieldAdjoin_54 : IntermediateField.adjoin F {t, y} = ⊤) {χ χ' : EmbeddingInProof K σ}
    (ht : χ.1 t = χ'.1 t) (hy : χ.1 y = χ'.1 y) : χ = χ' := by
  let S : IntermediateField F K := (RingHom.eqLocusField χ.1 χ'.1).toIntermediateField
    fun x => by
      show χ.1 (algebraMap F K x) = χ'.1 (algebraMap F K x)
      rw [← RingHom.comp_apply, χ.2, ← RingHom.comp_apply, χ'.2]
  have hS : IntermediateField.adjoin F {t, y} ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ht
    · exact hy
  apply Subtype.ext
  ext x
  have hx : x ∈ S := hS (intermediateFieldAdjoin_54 ▸ IntermediateField.mem_top)
  exact hx

theorem chartImpl (hB : AnalyticOnNhdSubfieldCondition) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : IsFunctionFieldImpl F K) (σ : F →+* ℂ) {t y u s d valueEqZero_14 morSubalgebraEndGt : K} (ht : Transcendental F t)
    (intermediateFieldAdjoin_54 : IntermediateField.adjoin F {t, y} = ⊤) (hd : d ≠ 0)
    (hu : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (hy : KaehlerDifferential.D F K y = valueEqZero_14 • KaehlerDifferential.D F K t)
    (hs : KaehlerDifferential.D F K s = morSubalgebraEndGt • KaehlerDifferential.D F K t)
    (χ₀ : EmbeddingInProof K σ) :
    ∃ (U V : Set ℂ) (xEqZero primeInProof fs : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧
      ContinuousOn xEqZero U ∧ DifferentiableOn ℂ primeInProof U ∧ ContinuousOn fs U ∧ Set.InjOn primeInProof U ∧
      (∀ χ : EmbeddingInProof K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 y = xEqZero (χ.1 t) ∧
        χ.1 u = primeInProof (χ.1 t) ∧ χ.1 d = deriv primeInProof (χ.1 t) ∧ χ.1 s = fs (χ.1 t)) ∧
      ∀ z ∈ U, z ∈ specIdentity σ → ∃ χ : EmbeddingInProof K σ, χ.1 t = z ∧ χ.1 y ∈ V := by
  obtain ⟨U1Impl, Vleft, f1, extInProof, hV1, ht1Impl, hy1, hf1, h1, e1⟩ := hB F K hK σ t y y valueEqZero_14 χ₀ ht intermediateFieldAdjoin_54 hy
  obtain ⟨U2Impl, Vright, f2, hU2Impl, hV2, ht2Impl, hy2, hf2, h2, -⟩ := hB F K hK σ t y u d χ₀ ht intermediateFieldAdjoin_54 hu
  obtain ⟨submonoidInProof_8, MvPolynomialHasSumCondition, f3Impl, hNormLeExp, hV3, addBound_7, hy3Impl, hf3Impl, h3, -⟩ := hB F K hK σ t y s morSubalgebraEndGt χ₀ ht intermediateFieldAdjoin_54 hs
  have hd0Impl : deriv f2 (χ₀.1 t) ≠ 0 := by
    rw [← (h2 χ₀ ht2Impl hy2).2]
    exact (map_ne_zero_iff _ χ₀.1.injective).2 hd
  have hstrict := (hf2.analyticAt (hU2Impl.mem_nhds ht2Impl)).hasStrictDerivAt
  obtain ⟨W, hWsubImpl, isOpenInProof_31, hWt⟩ := mem_nhds_iff.1 (hstrict.eventually_left_inverse hd0Impl)
  have hV : IsOpen (Vleft ∩ Vright ∩ MvPolynomialHasSumCondition) := (hV1.inter hV2).inter hV3
  have hUo : IsOpen (U1Impl ∩ f1 ⁻¹' (Vleft ∩ Vright ∩ MvPolynomialHasSumCondition) ∩ U2Impl ∩ submonoidInProof_8 ∩ W) :=
    (((hf1.continuousOn.isOpen_inter_preimage extInProof hV).inter hU2Impl).inter hNormLeExp).inter isOpenInProof_31
  have hHcov : f1 (χ₀.1 t) = χ₀.1 y := (h1 χ₀ ht1Impl hy1).1.symm
  refine ⟨U1Impl ∩ f1 ⁻¹' (Vleft ∩ Vright ∩ MvPolynomialHasSumCondition) ∩ U2Impl ∩ submonoidInProof_8 ∩ W, Vleft ∩ Vright ∩ MvPolynomialHasSumCondition, f1, f2, f3Impl, hUo, hV,
    ⟨⟨⟨⟨ht1Impl, ?_⟩, ht2Impl⟩, addBound_7⟩, hWt⟩, ⟨⟨hy1, hy2⟩, hy3Impl⟩,
    hf1.continuousOn.mono fun z hz => hz.1.1.1.1, hf2.mono fun z hz => hz.1.1.2,
    hf3Impl.continuousOn.mono fun z hz => hz.1.2, ?_, ?_, ?_⟩
  · show f1 (χ₀.1 t) ∈ Vleft ∩ Vright ∩ MvPolynomialHasSumCondition
    rw [hHcov]
    exact ⟨⟨hy1, hy2⟩, hy3Impl⟩
  · intro a ha b hb hab
    have hA : hstrict.localInverse f2 _ _ hd0Impl (f2 a) = a := hWsubImpl ha.2
    have hB' : hstrict.localInverse f2 _ _ hd0Impl (f2 b) = b := hWsubImpl hb.2
    rw [← hA, hab, hB']
  · intro χ hUMembership_2 hEqInProof_49
    exact ⟨(h1 χ hUMembership_2.1.1.1.1 hEqInProof_49.1.1).1, (h2 χ hUMembership_2.1.1.2 hEqInProof_49.1.2).1,
      (h2 χ hUMembership_2.1.1.2 hEqInProof_49.1.2).2, (h3 χ hUMembership_2.1.2 hEqInProof_49.2).1⟩
  · intro z hz hg
    obtain ⟨χ, hUMembership_2, hEqInProof_49⟩ := e1 z hz.1.1.1.1 hg
    refine ⟨χ, hUMembership_2, ?_⟩
    have : χ.1 y = f1 z := by
      rw [← hUMembership_2]
      exact (h1 χ (hUMembership_2 ▸ hz.1.1.1.1) hEqInProof_49).1
    rw [this]
    exact hz.1.1.1.2

end sIdentityPts

theorem sIdentityPts : ArithmeticSmoothCurveCondition_71 := by
  intro G hB F K _ _ _ _ hK σ t u s d ht hd hu
  classical
  obtain ⟨hfin, -, hbij⟩ := G.dimensionInProof F K hK.1
  have := hfin t ht
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F (IntermediateField.adjoin F {t})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin F {t}) K
  have intermediateFieldAdjoin_54 : IntermediateField.adjoin F {t, y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple, hy, IntermediateField.restrictScalars_top]
  have hsep := hbij t ⟨ht, inferInstance⟩
  obtain ⟨valueEqZero_14, hdy⟩ := hsep.2 (KaehlerDifferential.D F K y)
  obtain ⟨morSubalgebraEndGt, hds⟩ := hsep.2 (KaehlerDifferential.D F K s)
  choose U V xEqZero primeInProof fs hUo hVo htU hyV hfy hfu hfsImpl hinj hvalImpl hex using
    fun χ₀ => sIdentityPts.chartImpl hB hK σ ht intermediateFieldAdjoin_54 hd hu hdy.symm hds.symm χ₀
  by_cases hE : IsEmpty (EmbeddingInProof K σ)
  · refine ⟨fun _ => ∅, fun _ => id, fun _ => id, fun _ => id,
      { toFun := fun χ => hE.elim χ, invFun := fun x => (Set.notMem_empty _ x.2.2).elim,
        left_inv := fun χ => hE.elim χ, right_inv := fun x => (Set.notMem_empty _ x.2.2).elim },
      fun n => ⟨MeasurableSet.empty, Set.injOn_empty _, continuousOn_empty _,
        continuousOn_empty _, fun z hz => (Set.notMem_empty _ hz).elim⟩, fun χ => hE.elim χ⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨T, isPreconnectedInProof_12, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun χ₀ => U χ₀ ×ˢ V χ₀)
    fun χ₀ => (hUo χ₀).prod (hVo χ₀)
  have hcov : ∀ χ : EmbeddingInProof K σ, ∃ χ₀ ∈ T, χ.1 t ∈ U χ₀ ∧ χ.1 y ∈ V χ₀ := by
    intro χ
    have h : (χ.1 t, χ.1 y) ∈ ⋃ χ₀, U χ₀ ×ˢ V χ₀ := Set.mem_iUnion.2 ⟨χ, htU χ, hyV χ⟩
    rw [← hTU] at h
    obtain ⟨i, hiTImpl, hi⟩ := Set.mem_iUnion₂.1 h
    exact ⟨i, hiTImpl, hi.1, hi.2⟩
  have hTne : T.Nonempty := by
    obtain ⟨χ⟩ := hE
    obtain ⟨χ₀, h, -⟩ := hcov χ
    exact ⟨χ₀, h⟩
  obtain ⟨g, hg⟩ := isPreconnectedInProof_12.exists_eq_range hTne
  have hcov' : ∀ χ : EmbeddingInProof K σ, ∃ n, χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := by
    intro χ
    obtain ⟨χ₀, hT, h⟩ := hcov χ
    rw [hg] at hT
    obtain ⟨n, rfl⟩ := hT
    exact ⟨n, h⟩
  let M : ℕ → Set ℂ := fun n => {z | z ∈ U (g n) ∧ z ∈ sIdentityPts.specIdentity σ ∧
    ∀ k < n, ¬ (z ∈ U (g k) ∧ xEqZero (g n) z ∈ V (g k))}
  have hmem : ∀ χ : EmbeddingInProof K σ, χ.1 t ∈ M (Nat.find (hcov' χ)) := by
    intro χ
    have sp := Nat.find_spec (hcov' χ)
    refine ⟨sp.1, sIdentityPts.specIdentityMembership χ ht,
      fun k hk h => Nat.find_min (hcov' χ) hk ⟨h.1, ?_⟩⟩
    rw [(hvalImpl _ χ sp.1 sp.2).1]
    exact h.2
  let e : EmbeddingInProof K σ ≃ Σ n, M n :=
    { toFun := fun χ => ⟨Nat.find (hcov' χ), χ.1 t, hmem χ⟩
      invFun := fun x => Classical.choose (hex (g x.1) x.2.1 x.2.2.1 x.2.2.2.1)
      left_inv := by
        intro χ
        have sp := Nat.find_spec (hcov' χ)
        have hc := Classical.choose_spec
          (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)
        refine sIdentityPts.intermediateFieldRingHomEq intermediateFieldAdjoin_54 hc.1 ?_
        have ht' : (Classical.choose
            (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)).1 t ∈
            U (g (Nat.find (hcov' χ))) := by
          rw [hc.1]
          exact sp.1
        rw [(hvalImpl _ _ ht' hc.2).1, hc.1, ← (hvalImpl _ χ sp.1 sp.2).1]
      right_inv := by
        rintro ⟨n, z, hz⟩
        have hc := Classical.choose_spec (hex (g n) z hz.1 hz.2.1)
        set χ := Classical.choose (hex (g n) z hz.1 hz.2.1)
        have hP : χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := ⟨by rw [hc.1]; exact hz.1, hc.2⟩
        have hOneBound_24 : Nat.find (hcov' χ) = n := by
          refine le_antisymm (Nat.find_min' _ hP) ?_
          by_contra hle
          have hlt := not_le.1 hle
          have sp := Nat.find_spec (hcov' χ)
          refine hz.2.2 _ hlt ⟨by rw [← hc.1]; exact sp.1, ?_⟩
          rw [← hc.1, ← (hvalImpl _ χ hP.1 hP.2).1]
          exact sp.2
        exact Sigma.subtype_ext hOneBound_24 hc.1 }
  refine ⟨M, fun n => primeInProof (g n), fun n => deriv (primeInProof (g n)), fun n => fs (g n), e, ?_, ?_⟩
  · intro n
    have hM : M n = U (g n) ∩ sIdentityPts.specIdentity σ ∩
        ⋂ k, ⋂ (_ : k < n), (U (g n) ∩ U (g k) ∩ xEqZero (g n) ⁻¹' V (g k))ᶜ := by
      ext z
      simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun k hk h => c k hk ⟨h.1.2, h.2⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun k hk h => c k hk ⟨⟨a, h.1⟩, h.2⟩⟩⟩
    refine ⟨?_, (hinj (g n)).mono fun z hz => hz.1, (hfsImpl (g n)).mono fun z hz => hz.1,
      ((hfu (g n)).deriv (hUo (g n))).continuousOn.mono fun z hz => hz.1,
      fun z hz => ((hfu (g n)).differentiableAt ((hUo (g n)).mem_nhds hz.1)).hasDerivAt⟩
    rw [hM]
    refine ((hUo _).measurableSet.inter (sIdentityPts.measurableSetSpecIdentity σ)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_)
    exact (((hfy _).mono Set.inter_subset_left).isOpen_inter_preimage
      ((hUo _).inter (hUo _)) (hVo _)).measurableSet
  · intro χ
    have sp := Nat.find_spec (hcov' χ)
    exact ⟨rfl, (hvalImpl _ χ sp.1 sp.2).2⟩

end Arithmetic.SmoothCurve
