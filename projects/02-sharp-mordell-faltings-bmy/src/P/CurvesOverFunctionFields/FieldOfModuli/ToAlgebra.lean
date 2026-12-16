import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

namespace IffAdjoinImageComplMkSumComplTheory

open Module IntermediateField Cardinal

theorem trdegIdentity_25 {R S A : Type} [Field R] [Field S] [Field A] [Algebra S A]
    (e : R ≃+* S) :
    @Algebra.trdeg R A _ _ ((algebraMap S A).comp e.toRingHom).toAlgebra = Algebra.trdeg S A := by
  let _ : Algebra R A := ((algebraMap S A).comp e.toRingHom).toAlgebra
  have key : ∀ s : Set A,
      AlgebraicIndependent R ((↑) : s → A) ↔ AlgebraicIndependent S ((↑) : s → A) :=
    fun s =>
    (algebraicIndependent_ringHom_iff_of_comp_eq (x := ((↑) : s → A)) e (RingHom.id A)
      Function.injective_id rfl).symm
  apply le_antisymm
  · exact ciSup_le' fun s => ((key s.1).1 s.2).cardinalMk_le_trdeg
  · exact ciSup_le' fun s => ((key s.1).2 s.2).cardinalMk_le_trdeg

theorem algebraMapIdentity_241 {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] {ι : Type}
    [Finite ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) (J : Set ι) :
    ∃ ψ : ℂ →+* Ω, (∀ c, algebraMap ℂ Ω c ∈ Set.range ψ) ∧
      (∀ i ∉ J, b i ∈ Set.range ψ) ∧
      @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = #J := by
  classical
  let L : IntermediateField ℂ Ω := IntermediateField.adjoin ℂ (b '' Jᶜ)
  let K : IntermediateField L Ω := algebraicClosure L Ω
  have hIff_2 : ∀ x ∈ L, x ∈ K := fun x hx => K.algebraMap_mem (⟨x, hx⟩ : L)
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have hcont : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have mvPowerSeriesPderiv : #Ω ≤ #ℂ := by
    have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis' b hb
    have h2 : #ι ≤ #ℂ := (Cardinal.lt_aleph0_of_finite ι).le.trans hcont.le
    calc #Ω ≤ max (max #ℂ #ι) ℵ₀ := h1
      _ = #ℂ := by rw [max_eq_left h2, max_eq_left hcont.le]
  have hKInclusion_2 : #K ≤ #Ω := Cardinal.mk_le_of_injective Subtype.val_injective
  have hLtAleph0OfFinite : #ℂ ≤ #K :=
    Cardinal.mk_le_of_injective
      (f := fun c : ℂ => (⟨algebraMap ℂ Ω c, hIff_2 _ (L.algebraMap_mem c)⟩ : K))
      fun c c' h => (algebraMap ℂ Ω).injective (congrArg Subtype.val h)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := K) hcont
    (Cardinal.eq.mp (le_antisymm hLtAleph0OfFinite (hKInclusion_2.trans mvPowerSeriesPderiv)))
  have hrange : ∀ x ∈ K, x ∈ Set.range ((algebraMap K Ω).comp e.toRingHom) := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp⟩
  refine ⟨(algebraMap K Ω).comp e.toRingHom, fun c => hrange _ (hIff_2 _ (L.algebraMap_mem c)),
    fun i hi => hrange _ (hIff_2 _ (IntermediateField.subset_adjoin ℂ _ ⟨i, hi, rfl⟩)), ?_⟩
  rw [trdegIdentity_25]
  have hKL : Algebra.trdeg K Ω = Algebra.trdeg L Ω := by
    have : FaithfulSMul L K :=
      (faithfulSMul_iff_algebraMap_injective L K).mpr (algebraMap L K).injective
    have : FaithfulSMul K Ω :=
      (faithfulSMul_iff_algebraMap_injective K Ω).mpr (algebraMap K Ω).injective
    have h := trdeg_add_eq L K (A := Ω)
    rwa [trdeg_eq_zero, zero_add] at h
  have coeffInProof_52 : Algebra.trdeg ℂ L + Algebra.trdeg L Ω = #J + #(Jᶜ : Set ι) := by
    have : FaithfulSMul ℂ L :=
      (faithfulSMul_iff_algebraMap_injective ℂ L).mpr (algebraMap ℂ L).injective
    have : FaithfulSMul L Ω :=
      (faithfulSMul_iff_algebraMap_injective L Ω).mpr (algebraMap L Ω).injective
    rw [trdeg_add_eq ℂ L (A := Ω), ← hb.cardinalMk_eq_trdeg, Cardinal.mk_sum_compl]
  have hle1 : #(Jᶜ : Set ι) ≤ Algebra.trdeg ℂ L := by
    have hi : AlgebraicIndependent ℂ
        (fun i : (Jᶜ : Set ι) =>
          (⟨b i, IntermediateField.subset_adjoin ℂ _ ⟨i, i.2, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val (hb.1.comp _ Subtype.val_injective)
    exact hi.cardinalMk_le_trdeg
  have hle2 : #J ≤ Algebra.trdeg L Ω := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl J).mp hb.1).2
    have h' : AlgebraicIndependent L (fun j : J => b j) := by
      open scoped algebraAdjoinAdjoin in
      exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    exact h'.cardinalMk_le_trdeg
  have hfin : #J + #(Jᶜ : Set ι) < ℵ₀ := by
    rw [Cardinal.mk_sum_compl]; exact Cardinal.lt_aleph0_of_finite ι
  obtain ⟨n1, h1⟩ := Cardinal.lt_aleph0.mp ((self_le_add_right _ _).trans_lt (coeffInProof_52 ▸ hfin))
  obtain ⟨n2Impl, h2⟩ := Cardinal.lt_aleph0.mp ((self_le_add_left _ _).trans_lt (coeffInProof_52 ▸ hfin))
  obtain ⟨toNNRealSubmodule, h3⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite J)
  obtain ⟨powBoundInProof_3, h4⟩ := Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite (Jᶜ : Set ι))
  rw [hKL, h2, h3]
  rw [h1, h2, h3, h4] at coeffInProof_52
  rw [h1, h4] at hle1
  rw [h2, h3] at hle2
  norm_cast at coeffInProof_52 hle1 hle2 ⊢
  omega

theorem derivationEqKaehlerDifferential (hD : IntermediateFieldAdjoinCondition_3) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    [Fintype ι] [DecidableEq ι] {b : ι → Ω} (hb : IsTranscendenceBasis ℂ b) :
    ∃ p : ι → Derivation ℤ Ω Ω,
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
        d = ∑ i, d (b i) • p i := by
  have hU := (hD ℂ Ω).1 ι b hb 0
  choose p hp using fun i => (hU (fun j => if j = i then 1 else 0)).exists
  refine ⟨p, fun d hd => ?_⟩
  have hSumIdentity_28 : ∀ x, (∑ i, d (b i) • p i) x = ∑ i, d (b i) * p i x := fun x => by
    change Derivation.coeFnAddMonoidHom (∑ i, d (b i) • p i) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  apply (hU fun j => d (b j)).unique
  · exact ⟨fun c => by simpa using hd c, fun j => rfl⟩
  · refine ⟨fun c => ?_, fun j => ?_⟩
    · rw [hSumIdentity_28]
      simp [(hp _).1 c]
    · rw [hSumIdentity_28]
      simp [(hp _).2 j]

theorem finiteDimensionalEqGenus (hL : CardInjectiveSupportMonomialPrimes) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    [IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F) (hg : 2 ≤ genusImpl Ω F) :
    finrank Ω (X.R 2 0) = 3 * genusImpl Ω F - 3 := by
  have hdegImpl : ((2 : ℤ) • X.K + 0 : EqnLocallyOpensToBaseData Ω F).asIdealEqP = 2 * (2 * (genusImpl Ω F : ℤ) - 2) := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hL.ratFunc_7 Ω F X]
  have h := hL.ratFunc_10 Ω F ((2 : ℤ) • X.K + 0) (by rw [hdegImpl]; omega)
  rw [hdegImpl] at h
  have h' : (finrank Ω (X.R 2 0) : ℤ) = 3 * genusImpl Ω F - 3 := by
    unfold Frame.R
    rw [h]
    ring
  omega

theorem dEqZero_8 (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (hD : IntermediateFieldAdjoinCondition_3) {Ω F : Type} [Field Ω]
    [Field F] [Algebra ℂ Ω] [Algebra Ω F] [hc : IrreducibleSubmoduleCondition Ω F] (X : Frame Ω F)
    (hg : 2 ≤ genusImpl Ω F) (s : ℕ) (hs : Algebra.trdeg ℂ Ω = s)
    (hvImpl : ∀ q ∈ X.R 2 0,
      (∀ (d : Derivation ℤ Ω Ω) a, ProjectiveVarietiesCondition_3 d → RedAlgebraMapMapAlgebraMapOnFunData d a → flipCondition X a q = 0) → q = 0) :
    ∃ ψ : ℂ →+* Ω, @Algebra.trdeg ℂ Ω _ _ ψ.toAlgebra = (3 * genusImpl Ω F - 3 : ℕ) ∧
      ∀ d : Derivation ℤ Ω Ω, (∀ c, d (ψ c) = 0) → Flat F d → d = 0 := by
  classical
  have : IsAlgClosed Ω := hc.isAlgClosedInProof
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite B := by
    have h := hB.cardinalMk_eq_trdeg
    rw [hs] at h
    exact Cardinal.lt_aleph0_iff_finite.mp (h ▸ Cardinal.natCast_lt_aleph0)
  have : Fintype B := Fintype.ofFinite B
  let b : B → Ω := (↑)
  obtain ⟨p, hexpImpl⟩ := derivationEqKaehlerDifferential hD hB
  obtain ⟨-, θ, mulIdentity_8, hflatImpl, -⟩ := hP Ω F X
  let evalEqZero_3 : B → Module.Dual Ω (X.R 2 0) := fun i => θ (p i)
  have hDifferentiableAtEqDifferentiable : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap ℂ Ω c) = 0) →
      θ d = ∑ i, d (b i) • evalEqZero_3 i := by
    intro d hd
    conv_lhs => rw [hexpImpl d hd]
    rw [map_sum]
    simp only [map_smul]
    rfl
  let W : Submodule Ω (Module.Dual Ω (X.R 2 0)) := Submodule.span Ω (Set.range evalEqZero_3)
  have hcoImpl : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    have hq' : ∀ i, evalEqZero_3 i q = 0 := fun i => hq _ (Submodule.subset_span ⟨i, rfl⟩)
    have h0 := hvImpl q.1 q.2 fun d a hd ha => by
      rw [mulIdentity_8 d a ha q, hDifferentiableAtEqDifferentiable d hd]
      simp [hq']
    exact (Submodule.mem_bot Ω).mpr (Subtype.ext h0)
  have : FiniteDimensional Ω (X.R 2 0) := hL.ratFunc_5 Ω F _
  have hW : finrank Ω W = 3 * genusImpl Ω F - 3 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [hcoImpl, finrank_bot, add_zero, finiteDimensionalEqGenus hL X hg] at h
    exact h
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' Ω evalEqZero_3
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = 3 * genusImpl Ω F - 3 := by
    rw [← hW, ← finrank_span_eq_card hli, hspanImpl]
  obtain ⟨ψ, hRange_8, hAlgebraMapEqBy_7, htrImpl⟩ := algebraMapIdentity_241 hB (Set.range a)
  refine ⟨ψ, ?_, fun d hd hfl => ?_⟩
  · rw [htrImpl, Cardinal.mk_range_eq a ha, Cardinal.mk_fintype, hcard]
  have hdψ : ∀ x ∈ Set.range ψ, d x = 0 := by
    rintro _ ⟨c, rfl⟩
    exact hd c
  have hAlgebraMapIdentity_274 : ∀ c, d (algebraMap ℂ Ω c) = 0 := fun c => hdψ _ (hRange_8 c)
  have hout : ∀ i ∉ Set.range a, d (b i) = 0 := fun i hi => hdψ _ (hAlgebraMapEqBy_7 i hi)
  have hValuePos_26 : θ d = 0 := (hflatImpl d).2 hfl
  have hsum : ∑ k, d (b (a k)) • (evalEqZero_3 ∘ a) k = 0 := by
    rw [← hValuePos_26, hDifferentiableAtEqDifferentiable d hAlgebraMapIdentity_274]
    exact Fintype.sum_of_injective a ha _ _ (fun i hi => by simp [hout i hi]) fun k => rfl
  have hallImpl : ∀ i, d (b i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      exact Fintype.linearIndependent_iff.mp hli _ hsum k
    · exact hout i hi
  calc d = ∑ i, d (b i) • p i := hexpImpl d hAlgebraMapIdentity_274
    _ = 0 := by simp only [hallImpl, zero_smul, Finset.sum_const_zero]

end IffAdjoinImageComplMkSumComplTheory

open IffAdjoinImageComplMkSumComplTheory in
theorem toAlgebraInProof_4 : ArithmeticSubringConditionCondition_5 := by
  intro hL hP hD _ hV g hg
  obtain ⟨Ω, F, _, _, _, _, _, X, s, hgen, hs, hvImpl⟩ := hV g hg
  subst hgen
  obtain ⟨ψ, htrImpl, hfl⟩ := dEqZero_8 hL hP hD X hg s hs hvImpl
  exact ⟨Ω, F, _, _, ψ.toAlgebra, _, inferInstance, rfl, htrImpl, hfl⟩

end Arithmetic.FunctionFieldCurves.FieldOfModuli
