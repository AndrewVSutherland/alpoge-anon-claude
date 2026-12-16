import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.IsAlgClosedCondition
import P.EllipticTranscendence.PeriodLattices.ToFunConst
import P.EllipticTranscendence.PeriodLattices.EqZeroOrPosAbsurd
import P.EllipticTranscendence.UnlikelyIntersections.ValuationBound
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.UnlikelyIntersections.UnfoldENNReal
import P.EllipticTranscendence.UnlikelyIntersections.OfFunGerm
import P.EllipticTranscendence.UnlikelyIntersections.MvPolynomialAlgebraMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.C

open JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds MvPolynomial
open DimFinrankCondition_2 (aevalLeMul)

noncomputable section

theorem zMemMvPolynomial (S : Finset ℂ) : ∃ mvPolynomialInProof : IntermediateField ℚ ℂ, Countable mvPolynomialInProof ∧
    (∀ z : ℂ, IsAlgebraic mvPolynomialInProof z → z ∈ mvPolynomialInProof) ∧ ∀ c ∈ S, c ∈ mvPolynomialInProof := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hK1 : Countable K1 := by
    have e : (K1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) : Set ℂ) := by
      show ((K1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ))
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union S.countable_toSet)
    have h3 : ((K1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  let E : IntermediateField K1 ℂ := algebraicClosure K1 ℂ
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_⟩
  · have h1 : {z : ℂ | IsAlgebraic K1 z}.Countable := Algebraic.countable K1 ℂ
    have h2 : ((E.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
      h1.mono fun z hz => mem_algebraicClosure_iff.mp hz
    exact h2.to_subtype
  · intro z hz
    have h1 : IsAlgebraic E z := hz
    have h2 : z ∈ algebraicClosure E ℂ := mem_algebraicClosure_iff.mpr h1
    rw [algebraicClosure.algebraicClosure_eq_bot] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h2
    rw [← hw]
    exact w.2
  · intro c hc
    have h1 : c ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set ℂ) hc
    show c ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := K1) (A := ℂ) ⟨c, h1⟩

theorem algebraicClosureLeMvPolynomial {mvPolynomialInProof : IntermediateField ℚ ℂ} (h : ∀ z : ℂ, IsAlgebraic mvPolynomialInProof z → z ∈ mvPolynomialInProof) :
    algebraicClosure ℚ ℂ ≤ mvPolynomialInProof := by
  intro z hz
  exact h z ((mem_algebraicClosure_iff.mp hz).tower_top _)

theorem totalDegreeLeIdeal {n δ : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : MvPolynomialEvalCondition_9 Set.univ δ p) :
    ∃ bs : Finset (MvPolynomial (Fin n) ℂ), (∀ b ∈ bs, b ∈ p ∧ b.totalDegree ≤ δ) ∧
      p ≤ (Ideal.span (bs : Set (MvPolynomial (Fin n) ℂ))).radical := by
  classical
  set A : Set (MvPolynomial (Fin n) ℂ) :=
    {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} with hA
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) A).FG := IsNoetherian.noetherian _
  obtain ⟨bs, hHspanSubmodule, hspanImpl⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp hfg
  refine ⟨bs, fun b hb => ⟨(hHspanSubmodule hb).1, (hHspanSubmodule hb).2.1⟩, ?_⟩
  refine le_trans (le_of_eq h) ?_
  show (Ideal.span A).radical ≤ _
  rw [Ideal.span, hspanImpl]

theorem gMemRange_2 {n : ℕ} {mvPolynomialInProof : IntermediateField ℚ ℂ} {g : MvPolynomial (Fin n) ℂ}
    (h : ∀ c ∈ g.coeffs, c ∈ mvPolynomialInProof) : g ∈ Set.range (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem mvPolynomialEqTotalDegree_3 {n : ℕ} {mvPolynomialInProof : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) mvPolynomialInProof) :
    (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) G).totalDegree = G.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective G (RingHom.injective (algebraMap mvPolynomialInProof ℂ))]

theorem mvPolynomialEqVars {n : ℕ} {mvPolynomialInProof : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) mvPolynomialInProof) :
    (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) G).vars = G.vars :=
  MvPolynomial.vars_map_of_injective (p := G) (RingHom.injective (algebraMap mvPolynomialInProof ℂ))

theorem cardLeMvPolynomial {n : ℕ} {mvPolynomialInProof : IntermediateField ℚ ℂ} {ξ : Fin n → ℂ} {S : Finset (Fin n)}
    (h : AlgebraicIndependent mvPolynomialInProof (fun i : S => ξ i)) : S.card ≤ aevalLeMul mvPolynomialInProof ξ := by
  have h1 : ((S.card : ℕ) : ℕ∞) ≤ UnlikelyIntersections.setTrdeg mvPolynomialInProof (Set.range ξ) := by
    unfold UnlikelyIntersections.setTrdeg
    calc ((S.card : ℕ) : ℕ∞) = ENat.card S := by simp
      _ ≤ (Set.range (fun i : S => ξ i)).encard := h.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid mvPolynomialInProof ℂ).eRk (Set.range ξ) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun i : S => ξ i), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h.to_subtype_range
  rw [← DimFinrankCondition_2.subIff.rangeIdentity_34] at h1
  exact_mod_cast h1

theorem isAlgebraicAdjoin_3 {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ] (φ : K1 →+* K2)
    (hφ : ∀ c, algebraMap K2 ℂ (φ c) = algebraMap K1 ℂ c) {z : ℂ} (h : IsAlgebraic K1 z) :
    IsAlgebraic K2 z := by
  obtain ⟨p, hp0, hpz⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K2 ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext hφ
  rw [e, ← Polynomial.aeval_def]
  exact hpz

theorem isAlgebraicIntermediateField_2 {mvPolynomialInProof : IntermediateField ℚ ℂ} {A B : Set ℂ} {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof A) a) (hA : ∀ b ∈ A, IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof B) b) :
    IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof B) a := by
  rw [← UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentIffIsAlgebraic] at ha ⊢
  have h1 : A ⊆ (AlgebraicIndependent.matroid mvPolynomialInProof ℂ).closure B := fun b hb =>
    (UnlikelyIntersections.S.ERkEqToENatCRankEqTheory.algebraicIndependentIffIsAlgebraic B b).2 (hA b hb)
  exact (AlgebraicIndependent.matroid mvPolynomialInProof ℂ).closure_subset_closure_of_subset_closure h1 ha

theorem isAlgebraicMvPolynomial_2 {n : ℕ} {mvPolynomialInProof : IntermediateField ℚ ℂ} {x : Fin n → ℂ} (h : aevalLeMul mvPolynomialInProof x = 0) (i : Fin n) :
    IsAlgebraic mvPolynomialInProof (x i) := by
  by_contra hi
  have h1 : AlgebraicIndependent mvPolynomialInProof (fun j : ({i} : Finset (Fin n)) => x j) := by
    have : Subsingleton ({i} : Finset (Fin n)) := ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    exact (algebraicIndependent_singleton_iff ⟨i, Finset.mem_singleton_self i⟩).mpr
      (show Transcendental mvPolynomialInProof (x i) from hi)
  have h2 := cardLeMvPolynomial h1
  simp [h] at h2

theorem isAlgebraicIntermediateField_20 {n : ℕ} {mvPolynomialInProof : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ mvPolynomialInProof) {x : Fin n → ℂ}
    {T1 : Finset (Fin n)} {a i : Fin n} (ha : a ∈ T1) {N : ℕ} (h : DiscriminantCondition N (x a) (x i)) :
    IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof (x '' (T1 : Set (Fin n)))) (x i) := by
  have h1 := UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.eqZeroOrPosAbsurd_4 N (x a) (x i) h
  have hsub : ((IntermediateField.adjoin AlgebraicNumbersImpl {x a}).toSubfield : Set ℂ) ⊆
      (IntermediateField.adjoin mvPolynomialInProof (x '' (T1 : Set (Fin n)))).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_mono
    apply Set.union_subset_union
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hQb c.2⟩, rfl⟩
    · rintro _ rfl
      exact ⟨a, ha, rfl⟩
  let φ : IntermediateField.adjoin AlgebraicNumbersImpl {x a} →+* IntermediateField.adjoin mvPolynomialInProof (x '' (T1 : Set (Fin n))) :=
    { toFun := fun c => ⟨c, hsub c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact isAlgebraicAdjoin_3 φ (fun _ => rfl) h1

theorem algebraicIndependentEqMvPolynomial {n : ℕ} (mvPolynomialInProof : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T1 : Finset (Fin n))
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof (x '' (T1 : Set (Fin n)))) (x i)) :
    ∃ I : Finset (Fin n), I ⊆ T1 ∧ AlgebraicIndependent mvPolynomialInProof (fun i : I => x i) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof (x '' (I : Set (Fin n)))) (x i)) ∧ I.card = aevalLeMul mvPolynomialInProof x := by
  classical
  obtain ⟨I', hSubIffMvPolynomial, hIndepIdentity_70, hSubIffMvPolynomial_2⟩ := DimFinrankCondition_2.subIff.cardEqAlgebraicIndependent mvPolynomialInProof ℂ T1 (fun t : T1 => x t)
  let I : Finset (Fin n) := I'.map (Function.Embedding.subtype _)
  have hRangeIdentity_45 : x '' (I : Set (Fin n)) = Set.range (fun t : I' => x t) := by
    ext z
    simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  have hRangeIdentity_42 : x '' (T1 : Set (Fin n)) = Set.range (fun t : T1 => x t) := by
    ext z
    simp
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact t.2
  · have hf : ∀ i : I, ∃ t : I', (t : T1).1 = i.1 := fun i => by
      have h2 := i.2
      simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      obtain ⟨t, ht, he⟩ := h2
      exact ⟨⟨t, ht⟩, he⟩
    choose f hf using hf
    have hfinj : Function.Injective f := fun i j hij =>
      Subtype.ext ((hf i).symm.trans ((congrArg (fun t : I' => (t : T1).1) hij).trans (hf j)))
    have h3 := hIndepIdentity_70.comp f hfinj
    have e : (fun i : I => x i) = (fun t : I' => x t) ∘ f := by
      funext i
      simp only [Function.comp]
      rw [hf i]
    rw [e]
    exact h3
  · intro i
    rw [hRangeIdentity_45]
    refine isAlgebraicIntermediateField_2 (h i) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hSubIffMvPolynomial_2 ⟨t, ht⟩
  · have hcard : I.card = I'.card := Finset.card_map _
    rw [hcard, hSubIffMvPolynomial]
    apply le_antisymm
    · exact ExpConditionCondition_2.hMulEqMulLeMulOfNonnegLeft.rangeRangeIdentityLe _ _ fun t => (isAlgebraic_algebraMap (R := IntermediateField.adjoin mvPolynomialInProof (Set.range x))
        (A := ℂ) ⟨x t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩)
    · exact ExpConditionCondition_2.hMulEqMulLeMulOfNonnegLeft.rangeRangeIdentityLe _ _ fun i => by rw [← hRangeIdentity_42]; exact h i

theorem existsDisjoint_4 {n : ℕ} (ξ : Fin n → ℂ) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), Disjoint S J ∧ (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ DiscriminantCondition N (ξ i) (ξ a)) ∧
      ∀ i, i ∉ J → i ∉ S → ∃ s ∈ S, ∃ N, DiscriminantCondition N (ξ s) (ξ i) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i => i ∉ J)).powerset.filter
    (fun S => ∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ DiscriminantCondition N (ξ i) (ξ a))
  have hU0Impl : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  obtain ⟨S, hSU, hExistsMaxImageCard⟩ := Finset.exists_max_image U Finset.card ⟨∅, hU0Impl⟩
  simp only [U, Finset.mem_filter, Finset.mem_powerset] at hSU
  obtain ⟨disjointInProof_22, hAdjoinToSubfield_4⟩ := hSU
  refine ⟨S, ?_, hAdjoinToSubfield_4, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi hIMemRange
    have := disjointInProof_22 hi
    simp at this
    exact this hIMemRange
  · intro i hIMemRange hiS
    by_contra hno
    push Not at hno
    have hmem : insert i S ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using hIMemRange) disjointInProof_22, ?_⟩
      intro u hu v hvImpl huv N hN
      rw [Finset.mem_insert] at hu hvImpl
      rcases hu with rfl | hu <;> rcases hvImpl with rfl | hvImpl
      · exact huv rfl
      · exact hno v hvImpl N (JInvariantUnlikelyIntersections.J.hyNPos_2 N _ _ hN)
      · exact hno u hu N hN
      · exact hAdjoinToSubfield_4 u hu v hvImpl huv N hN
    have := hExistsMaxImageCard _ hmem
    rw [Finset.card_insert_of_notMem hiS] at this
    omega

theorem idealMembership_22 {n : ℕ} (mvPolynomialInProof : IntermediateField ℚ ℂ) (ξ : Fin n → ℂ) :
    ξ ∈ mvPolynomialAeval_3 (Ideal.map (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) mvPolynomialInProof →ₐ[mvPolynomialInProof] ℂ))) := by
  have h : Ideal.map (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) mvPolynomialInProof →ₐ[mvPolynomialInProof] ℂ)) ≤
      RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hF
  intro F hF
  exact RingHom.mem_ker.mp (h hF)

theorem isNoetherianNoetherian_5 (hB : IsAlgClosedCondition_2) (conjInProof_6 : IntermediateFieldDisjointCondition) (adjoinToSubfield : MvPolynomialAevalCondition_5) : IdealMvPolynomialCondition_13 := by
  intro n δ p q hδ hCutEqMin hopt
  classical
  obtain ⟨hq, hpq, hminImpl⟩ := hopt
  obtain ⟨valuationLtIsAlgebraic, hgs⟩ : q.FG := IsNoetherian.noetherian q
  obtain ⟨bs, hbs, hAdjoinToSubfield_2⟩ := totalDegreeLeIdeal hCutEqMin
  let coeffEqSupport : Fin n → ℂ := fun i => if h : ∃ c : ℂ, ∀ y ∈ mvPolynomialAeval_3 q, y i = c then h.choose else 0
  have hcst : ∀ i, (∃ c : ℂ, ∀ y ∈ mvPolynomialAeval_3 q, y i = c) → ∀ y ∈ mvPolynomialAeval_3 q, y i = coeffEqSupport i := by
    intro i h y hy
    simp only [coeffEqSupport, dif_pos h]
    exact h.choose_spec y hy
  obtain ⟨mvPolynomialInProof, hMvPolynomial_54, hMvPolynomial_59, hMvPolynomialExistsMaxImage⟩ := zMemMvPolynomial
    (valuationLtIsAlgebraic.biUnion (fun g => g.coeffs) ∪ bs.biUnion (fun g => g.coeffs) ∪ Finset.univ.image coeffEqSupport)
  have hQb : algebraicClosure ℚ ℂ ≤ mvPolynomialInProof := algebraicClosureLeMvPolynomial hMvPolynomial_59
  have hRangeIdentity_54 : ∀ g ∈ valuationLtIsAlgebraic, g ∈ Set.range (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ)) := fun g hg =>
    gMemRange_2 fun c hc => hMvPolynomialExistsMaxImage c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨g, hg, hc⟩))
  obtain ⟨x, hxq, -, hrel⟩ := UnlikelyIntersections.Z.CoeImPosOneCoeTheory.mvPolynomialIdentity_10 UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.faithfulSMulFaithfulSMulIffAlgebra
    UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.isAlgebraicAdjoin_13 mvPolynomialInProof hMvPolynomial_54 q hq valuationLtIsAlgebraic hgs hRangeIdentity_54
  have evalDerivative_2 : Ideal.map (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ))
      (RingHom.ker (aeval x : MvPolynomial (Fin n) mvPolynomialInProof →ₐ[mvPolynomialInProof] ℂ)) = q := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      exact hrel F (RingHom.mem_ker.mp hF)
    · rw [← hgs, Ideal.span_le]
      intro g hg
      obtain ⟨g0Impl, rfl⟩ := hRangeIdentity_54 g hg
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      have h1 := hxq _ (hgs ▸ Ideal.subset_span hg)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have hRingKrullDimIdentity_2 : trdegMvPolynomial q = aevalLeMul mvPolynomialInProof x := by
    have h := (hB n mvPolynomialInProof hMvPolynomial_59 x).2
    rwa [evalDerivative_2] at h
  let J : Finset (Fin n) := Finset.univ.filter fun i => IsAlgebraic mvPolynomialInProof (x i)
  have hJmem : ∀ i, i ∈ J ↔ IsAlgebraic mvPolynomialInProof (x i) := fun i => by simp [J]
  have hlinImpl : ∀ i, i ∈ J → ∃ c : mvPolynomialInProof, (c : ℂ) = x i := fun i hi =>
    ⟨⟨x i, hMvPolynomial_59 _ ((hJmem i).mp hi)⟩, rfl⟩
  have hJcImpl : ∀ i ∈ J, ∀ y ∈ mvPolynomialAeval_3 q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := hlinImpl i hi
    have h1 : MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
    have h2 := hy _ h1
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  have hJn : ∀ i, i ∉ J → ¬ ∃ c : ℂ, ∀ y ∈ mvPolynomialAeval_3 q, y i = c := by
    intro i hi h
    apply hi
    rw [hJmem, hcst i h x hxq]
    have h2 : coeffEqSupport i ∈ mvPolynomialInProof := hMvPolynomialExistsMaxImage _ (by simp)
    exact isAlgebraic_algebraMap (R := mvPolynomialInProof) (A := ℂ) ⟨coeffEqSupport i, h2⟩
  have hwne : {r : ℕ | CardCondition_61 (mvPolynomialAeval_3 q) r}.Nonempty :=
    ⟨n, Finset.univ, by simp, fun i => Or.inr ⟨i, Finset.mem_univ _, 1, fun y _ => UnlikelyIntersections.Z.EffectiveCaseTorsionCondition.ofFunInProof_2 _⟩⟩
  obtain ⟨T1, hPowEqOneLePow_21, coefficientNormInProof⟩ := Nat.sInf_mem hwne
  have valuationInProof_93 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, DiscriminantCondition N (x i) (x a) := by
    intro i hi
    rcases coefficientNormInProof i with h | ⟨a, ha, N, hN⟩
    · exact absurd h (hJn i hi)
    · exact ⟨a, ha, N, JInvariantUnlikelyIntersections.J.hyNPos_2 N _ _ (hN x hxq)⟩
  have hIsAlgebraicIdentity_10 : ∀ i, IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof (x '' (T1 : Set (Fin n)))) (x i) := by
    intro i
    by_cases hi : i ∈ J
    · exact ((hJmem i).mp hi).tower_top _
    · obtain ⟨a, ha, N, hN⟩ := valuationInProof_93 i hi
      exact isAlgebraicIntermediateField_20 hQb ha (JInvariantUnlikelyIntersections.J.hyNPos_2 N _ _ hN)
  obtain ⟨I, hIT, hIndepEqAlgebraicIndependent_2, hMvPolynomial_57, hEquivPerm_2⟩ := algebraicIndependentEqMvPolynomial mvPolynomialInProof x T1 hIsAlgebraicIdentity_10
  by_cases hd0Impl : trdegMvPolynomial q = 0
  · have hallImpl : ∀ i, i ∈ J := fun i => (hJmem i).mpr (isAlgebraicMvPolynomial_2 (hRingKrullDimIdentity_2 ▸ hd0Impl) i)
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [hd0Impl] at hS
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨c, hc⟩ := hlinImpl i (hallImpl i)
      have h1 : MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
      refine ⟨MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) (X i - C c), h1, ?_, ?_, ?_, fun _ => trivial⟩
      · intro h0
        have h2 := congrArg (MvPolynomial.eval (fun _ => (c : ℂ) + 1)) h0
        simp at h2
      · rw [mvPolynomialEqTotalDegree_3]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      · rw [mvPolynomialEqVars]
        intro j hj
        have h2 : j ∈ (X i : MvPolynomial (Fin n) mvPolynomialInProof).vars ∪ (C c : MvPolynomial (Fin n) mvPolynomialInProof).vars :=
          MvPolynomial.vars_sub_subset (X i) hj
        simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at h2
        simpa using h2
    · rintro i k N ⟨y1Impl, hy1, y2, hy2, hNeInProof⟩ -
      exact absurd ((hJcImpl i (hallImpl i) y1Impl hy1).trans (hJcImpl i (hallImpl i) y2 hy2).symm) hNeInProof
  have hIneImpl : I.Nonempty := by
    rw [← Finset.card_pos, hEquivPerm_2, ← hRingKrullDimIdentity_2]
    exact Nat.pos_of_ne_zero hd0Impl
  have hpos : ElimInrCondition_2 mvPolynomialInProof x J T1 I :=
    { logLeFinrank := hMvPolynomial_54, rNeEval := hQb, mem := hJmem, sub := hIT, ne := hIneImpl, ind := hIndepEqAlgebraicIndependent_2, alg := hMvPolynomial_57, ackGt := valuationInProof_93 }
  obtain ⟨ξ, hD, hlev, hclImpl⟩ := conjInProof_6 n δ mvPolynomialInProof mvPolynomialInProof x J T1 I le_rfl hpos hδ
  obtain ⟨hQp, hNatDegreeLeN_2⟩ := hB n mvPolynomialInProof hMvPolynomial_59 ξ
  set Q := Ideal.map (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ))
    (RingHom.ker (aeval ξ : MvPolynomial (Fin n) mvPolynomialInProof →ₐ[mvPolynomialInProof] ℂ)) with hQEqAdd
  have hEvalIdentity_36 : ξ ∈ mvPolynomialAeval_3 Q := idealMembership_22 mvPolynomialInProof ξ
  have hMvPolynomialIdentity_4 : ∀ F : MvPolynomial (Fin n) mvPolynomialInProof, aeval ξ F = 0 → MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) F ∈ Q :=
    fun F hF => Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hF)
  have hQq : Q ≤ q := by
    rw [hQEqAdd, Ideal.map_le_iff_le_comap]
    intro F hF
    exact hrel F (hD.1 F (RingHom.mem_ker.mp hF))
  have hpQ : p ≤ Q := by
    refine hAdjoinToSubfield_2.trans ((Ideal.radical_mono ?_).trans hQp.isRadical.radical.le)
    rw [Ideal.span_le]
    intro b hb
    have hbkImpl : b ∈ Set.range (MvPolynomial.map (algebraMap mvPolynomialInProof ℂ)) := gMemRange_2 fun c hc => hMvPolynomialExistsMaxImage c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨b, hb, hc⟩))
    obtain ⟨b0Impl, rfl⟩ := hbkImpl
    apply hMvPolynomialIdentity_4
    refine hD.2.1 b0Impl ?_ ?_
    · rw [← mvPolynomialEqTotalDegree_3]
      exact (hbs _ hb).2
    · have h1 := hxq _ (hpq (hbs _ hb).1)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have hMvPolynomialEqBy_22 : ∀ F : MvPolynomial (Fin n) AlgebraicNumbersImpl, aeval ξ F = 0 → MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ) F ∈ Q := by
    intro F hF
    have h1 := hMvPolynomialIdentity_4 (MvPolynomial.map (IntermediateField.inclusion hQb : _ →+* mvPolynomialInProof) F)
      (by rw [UnlikelyIntersections.Z.CoeImPosOneCoeTheory.mvPolynomialIdentity_135 hQb]; exact hF)
    rwa [UnlikelyIntersections.Z.CoeImPosOneCoeTheory.mvPolynomialIdentity_238] at h1
  have hAdjoinToSubfield : ∀ i ∈ J, ∀ y ∈ mvPolynomialAeval_3 Q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := hlinImpl i hi
    have h0 : aeval ξ (X i - C c : MvPolynomial (Fin n) mvPolynomialInProof) = 0 := by
      refine hD.2.1 _ ?_ (by simp [hc])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
        omega
      · rw [MvPolynomial.totalDegree_C]
        omega
    have h2 := hy _ (hMvPolynomialIdentity_4 _ h0)
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  obtain ⟨S, disjointInProof_22, hAdjoinToSubfield_4, hExistsMaxImageCard⟩ := existsDisjoint_4 ξ J
  have hSubalgebraEqLog : CardCondition_61 (mvPolynomialAeval_3 Q) S.card := by
    refine ⟨S, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ J
    · exact Or.inl ⟨x i, fun y hy => hAdjoinToSubfield i hi y hy⟩
    · by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, 1, fun y _ => UnlikelyIntersections.Z.EffectiveCaseTorsionCondition.ofFunInProof_2 _⟩
      · obtain ⟨s, hs, N, hN⟩ := hExistsMaxImageCard i hi hiS
        exact Or.inr ⟨s, hs, N, fun y hy => UnlikelyIntersections.Z.CoeImPosOneCoeTheory.eqZeroOrPosAbsurd_5 Q ξ hMvPolynomialEqBy_22 N s i hN y hy⟩
  have hcl' := hclImpl S disjointInProof_22 hAdjoinToSubfield_4
  have hgd : sInfCardCondition Q ≤ sInfCardCondition q := by
    have h1 : sInf {r : ℕ | CardCondition_61 (mvPolynomialAeval_3 Q) r} ≤ S.card := Nat.sInf_le hSubalgebraEqLog
    unfold sInfCardCondition
    rw [hNatDegreeLeN_2, hRingKrullDimIdentity_2, ← hEquivPerm_2]
    omega
  have hQeq : Q = q := by
    by_contra hNeInProof
    have h1 := hminImpl Q hQp hpQ (lt_of_le_of_ne hQq hNeInProof)
    exact absurd (lt_of_lt_of_le h1 hgd) (lt_irrefl _)
  have hMvPolynomialIdentity_8 : trdegMvPolynomial q = aevalLeMul mvPolynomialInProof ξ := hQeq ▸ hNatDegreeLeN_2
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rcases hD.2.2 S' with linearIndependentInProof_55 | ⟨G, hG0Impl, hRenameIdentity, hAdjoinToSubfield_3, mvPolynomialEval_42⟩
    · have h1 := cardLeMvPolynomial linearIndependentInProof_55
      omega
    · refine ⟨MvPolynomial.map (algebraMap mvPolynomialInProof ℂ) G, hQeq ▸ hMvPolynomialIdentity_4 G mvPolynomialEval_42, ?_, ?_, ?_, fun _ => trivial⟩
      · exact fun h0 => hG0Impl (MvPolynomial.map_injective _ (RingHom.injective (algebraMap mvPolynomialInProof ℂ))
          (h0.trans (map_zero _).symm))
      · rw [mvPolynomialEqTotalDegree_3]
        exact hRenameIdentity
      · rw [mvPolynomialEqVars]
        intro i hi
        exact hAdjoinToSubfield_3 i hi
  · rintro i k N ⟨y1Impl, hy1, y2, hy2, hNeInProof⟩ hN
    have hIMemRange : i ∉ J := fun hi => hNeInProof ((hJcImpl i hi y1Impl hy1).trans (hJcImpl i hi y2 hy2).symm)
    have mvPolynomialInProof_1029 : ξ ∈ mvPolynomialAeval_3 q := hQeq ▸ hEvalIdentity_36
    exact hlev i k N hIMemRange (hN ξ mvPolynomialInProof_1029)

end

end ModularOptimalSubvarieties.C
