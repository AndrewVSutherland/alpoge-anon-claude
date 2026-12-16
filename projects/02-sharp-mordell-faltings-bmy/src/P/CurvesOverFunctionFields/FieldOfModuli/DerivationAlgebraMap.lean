import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.IsBaseEncardSdiffCommTheory

open IntermediateField

theorem computablePredGt_10 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [FiniteDimensional Ω V] {r : ℕ} (hV : Module.finrank Ω V = r + 1) (v₀ : V) (hv₀ : v₀ ≠ 0)
    (S : Set V) (hS : ⊤ ≤ Submodule.span Ω (insert v₀ S)) :
    ∃ e : Fin r → V, (∀ i, e i ∈ S) ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), c₀ • v₀ + ∑ i, c i • e i = 0 → c₀ = 0 ∧ c = 0 := by
  classical
  obtain ⟨b, hbt, hsbImpl, hspanImpl, hli⟩ := exists_linearIndepOn_extension (v := id)
    (s := {v₀}) (t := insert v₀ S) ((linearIndepOn_singleton_iff Ω).2 hv₀)
    (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  simp only [Set.image_id] at hspanImpl
  have linearIndependentInProof_54 : LinearIndependent Ω ((↑) : b → V) := hli
  have htop : ⊤ ≤ Submodule.span Ω (Set.range ((↑) : b → V)) := by
    rw [Subtype.range_coe]
    exact hS.trans (Submodule.span_le.2 hspanImpl)
  let bas := Module.Basis.mk linearIndependentInProof_54 htop
  have : Finite b := Module.Finite.finite_basis bas
  have : Fintype b := Fintype.ofFinite b
  have hcb : Fintype.card b = r + 1 := by
    rw [← hV, Module.finrank_eq_card_basis bas]
  let a : b := ⟨v₀, hsbImpl rfl⟩
  have hca : Fintype.card {x : b // x ≠ a} = r := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe a)
    rw [Fintype.card_option, hcb] at h
    omega
  let e' : Fin r ≃ {x : b // x ≠ a} := (Fintype.equivFinOfCardEq hca).symm
  refine ⟨fun i => ((e' i : b) : V), fun i => ?_, fun c₀ c h => ?_⟩
  · rcases hbt (e' i : b).2 with h | h
    · exact absurd (Subtype.ext h) (e' i).2
    · exact h
  · have hf : LinearIndependent Ω
        (fun o : Option (Fin r) => ((Equiv.optionSubtypeNe a (o.map e') : b) : V)) :=
      linearIndependentInProof_54.comp _ ((Equiv.optionSubtypeNe a).injective.comp (Option.map_injective e'.injective))
    have h0 := Fintype.linearIndependent_iff.1 hf (fun o => o.elim c₀ c)
      (by simpa [Fintype.sum_option, a] using h)
    exact ⟨h0 none, funext fun i => h0 (some i)⟩

variable {L Ω : Type} [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] {t : Ω}

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem sumIdentity_519 {ι : Type} (s : Finset ι) (f : ι → Derivation ℤ Ω Ω) (z : Ω) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem isTranscendenceBasisGt_5 (hb : ElimInrCondition L t) : IsTranscendenceBasis L (fun _ : Unit => t) := by
  have hai : AlgebraicIndependent L (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.2 hb.trans
  refine hai.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [Set.range_const]
  exact (IntermediateField.isAlgebraic_adjoin_iff_top (F := L) (s := {t}) (S := Ω)).1 hb.alg

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem dIdentity_31 (hD : IntermediateFieldAdjoinCondition_3) (hb : ElimInrCondition L t) {D D' : Derivation ℤ Ω Ω}
    (h : ∀ c, D (algebraMap L Ω c) = 0) (h' : ∀ c, D' (algebraMap L Ω c) = 0) (ht : D t = D' t) :
    D = D' := by
  have := hb.char
  exact ((hD L Ω).1 Unit _ (isTranscendenceBasisGt_5 hb) 0 (fun _ => D t)).unique
    ⟨fun c => by simpa using h c, fun _ => rfl⟩ ⟨fun c => by simpa using h' c, fun _ => ht.symm⟩

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem intermediateFieldEqAlgebraMap (hD : IntermediateFieldAdjoinCondition_3) (hb : ElimInrCondition L t) (δ : Derivation ℤ L L) :
    ∃ D : Derivation ℤ Ω Ω, D t = 0 ∧ ∀ c, D (algebraMap L Ω c) = algebraMap L Ω (δ c) := by
  have := hb.char
  obtain ⟨D, ⟨h1, h2⟩, -⟩ := (hD L Ω).1 Unit _ (isTranscendenceBasisGt_5 hb)
    ((Algebra.linearMap L Ω).compDer δ) (fun _ => 0)
  exact ⟨D, h2 (), fun c => h1 c⟩

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem valueNeZero_28 (hD : IntermediateFieldAdjoinCondition_3) (hb : ElimInrCondition L t) {d₀ : Derivation ℤ Ω Ω}
    (h1 : d₀ t = 1) (h0 : ∀ c, d₀ (algebraMap L Ω c) = 0) {x : Ω} (hx : Transcendental L x) :
    d₀ x ≠ 0 := by
  have := hb.char
  intro hx0
  apply hx
  rw [(hD L Ω).2 x]
  intro D hD'
  have hD0 : D = D t • d₀ :=
    dIdentity_31 hD hb hD' (fun c => by simp [h0]) (by simp [h1])
  rw [hD0]
  simp [hx0]

variable (L t) in
def derivationAlgebraMap_2 (Y : Set Ω) : Set (Y → Ω) :=
  {v | ∃ D : Derivation ℤ Ω Ω, ProjectiveVarietiesCondition_3 D ∧ D t = 0 ∧ (∀ c, ∃ c', D (algebraMap L Ω c) = algebraMap L Ω c') ∧
    v = fun y : Y => D y}

theorem topLeSubmodule_4 (hD : IntermediateFieldAdjoinCondition_3) (hb : ElimInrCondition L t) {d₀ : Derivation ℤ Ω Ω}
    (h1 : d₀ t = 1) (h0 : ∀ c, d₀ (algebraMap L Ω c) = 0) (Y : Set Ω) (matroidIsBaseIff : Y.Finite)
    (hY : AlgebraicIndepOn ℂ id Y) :
    ⊤ ≤ Submodule.span Ω (insert (fun y : Y => d₀ y) (derivationAlgebraMap_2 L t Y)) := by
  classical
  have := hb.char
  have : Finite Y := matroidIsBaseIff
  have hFLNePolynomial : FaithfulSMul ℂ L :=
    (faithfulSMul_iff_algebraMap_injective ℂ L).2 (algebraMap ℂ L).injective
  have hFaithfulSMulIdentity : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).2 (algebraMap ℂ Ω).injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ L
  have hT := hB.sumElim_comp (isTranscendenceBasisGt_5 hb)
  set T : Unit ⊕ B → Ω := Sum.elim (fun _ : Unit => t) (algebraMap L Ω ∘ ((↑) : B → L)) with hTdef
  have hAlgebraicIndependentIdentity_26 : (AlgebraicIndependent.matroid ℂ Ω).IsBase (Set.range T) :=
    AlgebraicIndependent.matroid_isBase_iff.2 hT.to_subtype_range
  have hAlgebraicIndependentIdentity_6 : (AlgebraicIndependent.matroid ℂ Ω).Indep Y :=
    AlgebraicIndependent.matroid_indep_iff.2 hY
  have hspImpl : (AlgebraicIndependent.matroid ℂ Ω).Spanning (Y ∪ Set.range T) :=
    hAlgebraicIndependentIdentity_26.spanning.superset Set.subset_union_right (by simp)
  obtain ⟨U, hU, hPosIdentity_2, hUsubImpl⟩ := hAlgebraicIndependentIdentity_6.exists_isBase_subset_spanning hspImpl Set.subset_union_left
  have hUbImpl : IsTranscendenceBasis ℂ ((↑) : U → Ω) := AlgebraicIndependent.matroid_isBase_iff.1 hU
  have hfin : (Set.range T \ U).Finite := by
    rw [← Set.encard_lt_top_iff, hAlgebraicIndependentIdentity_26.encard_sdiff_comm hU]
    refine lt_of_le_of_lt (Set.encard_le_encard fun z hz => ?_) matroidIsBaseIff.encard_lt_top
    rcases hUsubImpl hz.1 with h | h
    · exact h
    · exact absurd h hz.2
  have hinj : Function.Injective fun b : B => algebraMap L Ω b :=
    (algebraMap L Ω).injective.comp Subtype.val_injective
  have hGf : ((fun b : B => algebraMap L Ω b) ⁻¹' ((Set.range T \ U) ∪ Y)).Finite :=
    (hfin.union matroidIsBaseIff).preimage hinj.injOn
  set G := hGf.toFinset with hG
  have hδ : ∀ b : B, ∃ δ : Derivation ℤ L L, (∀ c : ℂ, δ (algebraMap ℂ L c) = 0) ∧
      ∀ b' : B, δ b' = if b' = b then 1 else 0 := fun b => by
    obtain ⟨δ, ⟨h1, h2⟩, -⟩ := (hD ℂ L).1 B _ hB 0 (fun b' => if b' = b then 1 else 0)
    exact ⟨δ, fun c => by simpa using h1 c, h2⟩
  choose δ hValueNonneg hδ1 using hδ
  choose Dd hDt hDL using fun b => intermediateFieldEqAlgebraMap hD hb (δ b)
  have hAlgebraMapIdentity_185 : ∀ b (c : ℂ), Dd b (algebraMap ℂ Ω c) = 0 := fun b c => by
    rw [IsScalarTower.algebraMap_apply ℂ L Ω, hDL, hValueNonneg, map_zero]
  have hmem : ∀ b, (fun y : Y => Dd b y) ∈ derivationAlgebraMap_2 L t Y :=
    fun b => ⟨Dd b, hAlgebraMapIdentity_185 b, hDt b, fun c => ⟨δ b c, hDL b c⟩, rfl⟩
  have hAlgebraMapIdentity_188 : ∀ c : ℂ, d₀ (algebraMap ℂ Ω c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ L Ω, h0]
  rw [← (Pi.basisFun Ω Y).span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y0Impl, rfl⟩
  obtain ⟨E, ⟨hE0, hE1⟩, -⟩ :=
    (hD ℂ Ω).1 U _ hUbImpl 0 (fun z => if (z : Ω) = y0Impl then 1 else 0)
  have hrep : E = E t • d₀ + ∑ b ∈ G, E (algebraMap L Ω b) • Dd b := by
    refine ((hD ℂ Ω).1 _ T hT 0 (fun i => E (T i))).unique ⟨hE0, fun _ => rfl⟩ ⟨fun c => ?_, ?_⟩
    · simp [hAlgebraMapIdentity_188, hAlgebraMapIdentity_185]
    · rintro (u | b')
      · simp [T, h1, hDt]
      · simp only [T, Sum.elim_inr, Function.comp_apply, Derivation.add_apply,
          Derivation.smul_apply, sumIdentity_519, h0, hDL, hδ1, smul_eq_mul, mul_zero, zero_add]
        simp only [apply_ite (algebraMap L Ω), map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, hG, Set.Finite.mem_toFinset]
        split_ifs with hb'
        · rfl
        · have hEqInProof_35 : algebraMap L Ω b' ∈ Set.range T := ⟨Sum.inr b', rfl⟩
          have hbUImpl : algebraMap L Ω b' ∈ U := by
            by_contra hn
            exact hb' (Or.inl ⟨hEqInProof_35, hn⟩)
          have hAlgebraMapEqHb : algebraMap L Ω b' ∉ Y := fun hn => hb' (Or.inr hn)
          have := hE1 ⟨_, hbUImpl⟩
          simp only at this
          rw [this]
          split_ifs with h
          · exact absurd (h ▸ y0Impl.2) hAlgebraMapEqHb
          · rfl
  have mulLeAdd : Pi.basisFun Ω Y y0Impl = E t • (fun y : Y => d₀ y) +
      ∑ b ∈ G, E (algebraMap L Ω b) • (fun y : Y => Dd b y) := by
    funext y
    have hy := congrArg (fun D : Derivation ℤ Ω Ω => D (y : Ω)) hrep
    simp only [Derivation.add_apply, Derivation.smul_apply, sumIdentity_519] at hy
    rw [hE1 ⟨y, hPosIdentity_2 y.2⟩] at hy
    simp only [Pi.basisFun_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul] at hy ⊢
    rw [← hy]
    simp only [Subtype.ext_iff]
  rw [mulLeAdd]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (hmem b))))

end Arithmetic.FunctionFieldCurves.FieldOfModuli.IsBaseEncardSdiffCommTheory

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open IsBaseEncardSdiffCommTheory

theorem unfoldChar : CoreCondition_6 := by
  unfold CoreCondition_6 IntermediateFieldTrdegCondition_2
  rintro hD L Ω _ _ _ _ _ _ t hb K r hK ⟨x, hxK, hxTImpl⟩
  classical
  have := hb.char
  obtain ⟨d₀, ⟨h0, h1⟩, -⟩ := (hD L Ω).1 Unit _ (isTranscendenceBasisGt_5 hb) 0 (fun _ => 1)
  replace h0 : ∀ c, d₀ (algebraMap L Ω c) = 0 := fun c => by simpa using h0 c
  replace h1 : d₀ t = 1 := h1 ()
  let algebraMapRatFunc : K := ⟨x, hxK⟩
  have hTranscendentalIdentity_6 : Transcendental ℂ algebraMapRatFunc := fun h =>
    hxTImpl ((h.algHom K.val).extendScalars (algebraMap ℂ L).injective)
  obtain ⟨u, hxu, hu⟩ := exists_isTranscendenceBasis_superset (R := ℂ) (A := K) (s := {algebraMapRatFunc})
    (by rw [AlgebraicIndepOn, algebraicIndependent_unique_type_iff]; exact hTranscendentalIdentity_6)
  have hcard : Cardinal.mk u = (r + 1 : ℕ) := hu.cardinalMk_eq_trdeg.trans hK
  have hCardinalIdentity_3 : u.Finite := Cardinal.mk_lt_aleph0_iff.1 (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
  have : Fintype u := hCardinalIdentity_3.fintype
  have hcu : Fintype.card u = r + 1 := by
    have := Cardinal.mk_fintype u
    exact_mod_cast this.symm.trans hcard
  set Y : Set Ω := (Subtype.val : K → Ω) '' u with hAlgebraMapEqAeval
  have hY : AlgebraicIndepOn ℂ id Y :=
    (hu.1.map' (f := K.val) Subtype.val_injective).image
  have matroidIsBaseIff : Y.Finite := hCardinalIdentity_3.image _
  have : Fintype Y := matroidIsBaseIff.fintype
  have hV : Module.finrank Ω (Y → Ω) = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card,
      ← Fintype.card_congr (Equiv.Set.image _ u Subtype.val_injective), hcu]
  have hExpEqTransLe : x ∈ Y := ⟨algebraMapRatFunc, hxu rfl, rfl⟩
  have hR0Impl : (fun y : Y => d₀ y) ≠ 0 := fun h =>
    valueNeZero_28 hD hb h1 h0 hxTImpl (congrFun h ⟨x, hExpEqTransLe⟩)
  obtain ⟨e, he, hind⟩ := computablePredGt_10 hV _ hR0Impl (derivationAlgebraMap_2 L t Y) (topLeSubmodule_4 hD hb h1 h0 Y matroidIsBaseIff hY)
  simp only [derivationAlgebraMap_2, Set.mem_ofPred_eq] at he
  choose D matroidIsBaseIff_2 hDt hDL hDe using he
  refine ⟨d₀, D, ⟨h1, h0⟩, fun i => ⟨matroidIsBaseIff_2 i, hDt i, hDL i⟩, fun c₀ c hc => hind c₀ c ?_⟩
  funext y
  obtain ⟨w, -, hw⟩ := y.2
  have := hc y (hw ▸ w.2)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hDe, smul_eq_mul, Pi.zero_apply]
  exact this

end Arithmetic.FunctionFieldCurves.FieldOfModuli
