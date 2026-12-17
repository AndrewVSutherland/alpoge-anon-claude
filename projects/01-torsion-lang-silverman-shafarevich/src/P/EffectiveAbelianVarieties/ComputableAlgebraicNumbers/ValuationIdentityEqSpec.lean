import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.TransitionMap
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.MapListSumCount
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.DerivationIntermediateFieldCondition

namespace ComputableAlgebraicNumbers

open ComputableAlgebraicNumbers.K MvPolynomial

theorem appIdentity_2 (M : snocLast) [NumberField M] : ∃ α, M = gen α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  refine ⟨α, ?_⟩
  exact (IntermediateField.lift_top ℚ M).symm.trans
    ((congrArg IntermediateField.lift hα.symm).trans (IntermediateField.lift_adjoin_simple ℚ M α))

variable [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {K : Type} [Field K] [IsAlgClosed K] {ε : AlgebraicNumbers →+* K}

theorem commuteInProof.aevalNeEval {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    {Z : (∀ j, d j → K) → Prop} (h : commuteInProof ε fun x : (Σ j, d j) → K => Z fun j k => x ⟨j, k⟩)
    (k : ∃ S : Finset (MvPolynomial (Σ j, d j) R), ∀ P, (∀ j, P j ≠ 0) →
      (EvalCondition_2 (ε.comp (algebraMap R AlgebraicNumbers)) S P ↔ Z P)) :
    ComputableCondition_4 (aMembership_13 R _) fun S => ∀ P, (∀ j, P j ≠ 0) → (EvalCondition_2 (ε.comp (algebraMap R AlgebraicNumbers)) S P ↔ Z P) := by
  refine .existsEncArr (ComputablePred.to_re ((IsHomogeneousCondition.decide (ε := ε)
    (P := fun (L : List idealInProof_3) (x : (Σ j, d j) → K) =>
    (∀ j, (fun k => x ⟨j, k⟩) ≠ 0) → (EvalCondition_2 (ε.comp (algebraMap R AlgebraicNumbers)) (aMembership_13 R _ L)
      (fun j k => x ⟨j, k⟩) ↔ Z fun j k => x ⟨j, k⟩))
    (.instMaxInProof (.frameGt_2 fun j => (IsHomogeneousCondition.inlIdentityIffIntermediateField fun k => (⟨j, k⟩ : Σ j, d j)).negDotProduct)
      (.iff (.algebraMapGt_11 .idImpl fun j k => .existsArithmeticAbelianHeights _) (IsHomogeneousCondition.comp h (.const ()))))).of_eq fun L =>
    ⟨fun h P => h fun s => P s.1 s.2, fun h x => h _⟩)) ?_
  obtain ⟨S, k⟩ := k
  obtain ⟨L, rfl⟩ := surjectiveInProof_25 S
  exact ⟨L, k⟩

theorem commuteInProof.aevalEqRange [Fintype κ] {P : (κ → K) → K → Prop}
    (h : commuteInProof ε fun x : Option κ → K => P (fun k => x (some k)) (x none))
    (hf : ∀ x, {y | P x y}.Finite) : ComputableCondition_4 (aMembership_13 AlgebraicNumbers (Option κ)) fun S => ∀ x y, P x y →
      ∃ s ∈ S, eval₂ ε (fun o : Option κ => o.elim y x) s = 0 ∧
        ∃ z, eval₂ ε (fun o : Option κ => o.elim z x) s ≠ 0 := by
  classical
  refine .existsEncArr ((IsHomogeneousCondition.decide (ε := ε) (P := fun (L : List idealInProof_3) (v : Option κ → K) =>
    P (fun k => v (some k)) (v none) → ∃ m ∈ L,
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (mNePolynomial AlgebraicNumbers _ m) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (mNePolynomial AlgebraicNumbers _ m) ≠ 0)
    (.instMaxInProof (IsHomogeneousCondition.comp h (.const ())) (IsHomogeneousCondition.computableMem (P := fun (a : List idealInProof_3 × idealInProof_3) _ (v : Option κ → K) =>
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (mNePolynomial AlgebraicNumbers _ a.2) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (mNePolynomial AlgebraicNumbers _ a.2) ≠ 0)
      (.depGt (matrixInProof_24.eq (.mNePolynomial .snd fun o => by cases o <;> exact .existsArithmeticAbelianHeights _) .aevalIff)
        (.reindexElimGt (matrixInProof_24.eq (.mNePolynomial .snd fun o => by cases o <;> exact .existsArithmeticAbelianHeights _) .aevalIff).negDotProduct)) .id))).of_eq
    fun L => ?_).to_re ?_
  · simp only [aMembership_13, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    exact ⟨fun h x y => h fun o => o.elim y x, fun h v => h _ _⟩
  obtain ⟨Q, -, hQ, eQImpl⟩ := IsHomogeneousCondition.lift h
  obtain ⟨C, hC, k⟩ := hQ ()
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hC
  have k' : ∀ x y, P x y ↔ ∃ c ∈ T,
      (∀ i, eval₂Hom ε (fun o : Option κ => o.elim y x) (c.g i) = 0) ∧
        eval₂Hom ε (fun o : Option κ => o.elim y x) c.f ≠ 0 := fun x y =>
    ((eQImpl () ⟨⟩ fun o => o.elim y x).trans (k K ε fun o => o.elim y x)).trans (ringHomIff_3 _ T)
  obtain ⟨L, hL⟩ := surjectiveInProof_25 (T.biUnion fun c => Finset.univ.image c.g)
  refine ⟨L, fun x y hy => ?_⟩
  rw [hL]
  obtain ⟨c, hc, h1, h2⟩ := (k' x y).1 hy
  by_contra hn
  push Not at hn
  have h3 : ∀ i z, eval₂ ε (fun o : Option κ => o.elim z x) (c.g i) = 0 := fun i =>
    hn _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (h1 i)
  let g := (optionEquivLeft AlgebraicNumbers κ c.f).map (eval₂Hom ε x)
  have h4 : ∀ z, eval₂Hom ε (fun o : Option κ => o.elim z x) c.f = g.eval z := fun z =>
    evalEqOptionEquivLeft ε x z c.f
  have g0Impl : g ≠ 0 := fun e => h2 (by rw [h4, e, Polynomial.eval_zero])
  refine Set.infinite_univ (((hf x).union (Polynomial.finite_setOfPred_isRoot g0Impl)).subset
    fun z _ => ?_)
  by_cases e : g.eval z = 0
  · exact Or.inr e
  · exact Or.inl ((k' x z).2 ⟨c, hc, fun i => h3 i z, by rwa [h4]⟩)

theorem relativeInequalityAtComputable [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : IsHomogeneousCondition (Ω := fun _ => K) (SingletonEmbeddingFamily ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none))
    {n : A → ℕ} (hn : Computable n) :
    IsHomogeneousCondition (Ω := fun _ => K) (SingletonEmbeddingFamily ε) fun a _ x => {y | P a x y}.encard ≤ n a := by
  refine (IsHomogeneousCondition.card (P := fun a _ x (y : Unit → K) => P a x (y ()))
    (h.reindexImpl fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit)) hn).congr fun a _ x =>
    iff_of_eq (congrArg (· ≤ _) ?_)
  exact Set.encard_congr ((Equiv.funUnique Unit K).subtypeEquiv fun _ => Iff.rfl)

omit [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] in
theorem elimBound_18 {Q : ComputableAlgebraicNumbers.K.ValuationSubmonoidCondition AlgebraicNumbers (Option ι)} (h : submoduleInProof_43 Q) (ε : AlgebraicNumbers →+* K) : ∃ n : ℕ, ∀ x : ι → K,
    {y | Q K ε fun o => o.elim y x}.encard ≤ n ∨ {y | ¬ Q K ε fun o => o.elim y x}.encard ≤ n := by
  classical
  refine h.induction ε (T := fun X => ∃ n : ℕ, ∀ x : ι → K,
    {y | (fun o : Option ι => o.elim y x) ∈ X}.encard ≤ n ∨
      {y | (fun o : Option ι => o.elim y x) ∉ X}.encard ≤ n) (fun s => ?_)
    (fun X ⟨n, hn⟩ => ⟨n, fun x => by simpa using (hn x).symm⟩) fun X Y ⟨n, hn⟩ ⟨m, hm⟩ => ?_
  · refine ⟨(optionEquivLeft AlgebraicNumbers ι s).natDegree, fun x => ?_⟩
    have e := fun y => evalEqOptionEquivLeft ε x y s
    simp only [coe_eval₂Hom] at e
    simp only [Set.mem_ofPred_eq, e]
    by_cases z : (optionEquivLeft AlgebraicNumbers ι s).map (eval₂Hom ε x) = 0
    · simp [z]
    · left
      refine (Set.encard_le_encard (t := ((optionEquivLeft AlgebraicNumbers ι s).map
        (eval₂Hom ε x)).roots.toFinset) fun y hy => Finset.mem_coe.2 (Multiset.mem_toFinset.2
          ((Polynomial.mem_roots z).2 hy))).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  · refine ⟨n + m, fun x => ?_⟩
    rw [Nat.cast_add]
    rcases hn x with a | a
    · rcases hm x with b | b
      · exact .inl ((Set.encard_union_le _ _).trans (add_le_add a b))
      · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inr c)) (b.trans le_add_self))
    · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inl c)) (a.trans le_self_add))

theorem IsHomogeneousCondition.adjoinIntegralClosure [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : IsHomogeneousCondition (Ω := fun _ => K) (SingletonEmbeddingFamily ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none)) :
    IsHomogeneousCondition (Ω := fun _ => K) (SingletonEmbeddingFamily ε) fun a _ x => {y | P a x y}.Finite := by
  obtain ⟨n, n1, n2Impl⟩ := affineHeightIdeal.matrixIdentity_54 (r := fun a (n : ℕ) =>
      ∀ x, {y | P a x y}.encard ≤ n ∨ {y | ¬ P a x y}.encard ≤ n)
    (IsHomogeneousCondition.decide (ε := ε) (.instLogDetMax_2 (relativeInequalityAtComputable (P := fun a : A × ℕ => P a.1) (h.comp .fst) .snd)
      (relativeInequalityAtComputable (P := fun (a : A × ℕ) x y => ¬ P a.1 x y) (h.comp .fst).negDotProduct .snd))) fun a => by
    obtain ⟨Q, -, hQ, eQImpl⟩ := IsHomogeneousCondition.lift h
    obtain ⟨n, hn⟩ := elimBound_18 (hQ a) ε
    refine ⟨n, fun x => ?_⟩
    have : ∀ y, P a x y ↔ Q a K ε fun o => o.elim y x := fun y => eQImpl a ⟨⟩ fun o => o.elim y x
    simpa only [this] using hn x
  refine (relativeInequalityAtComputable h n1).congr fun a _ x => ⟨Set.finite_of_encard_le_coe, fun f => ?_⟩
  exact (n2Impl a x).resolve_right fun c => Set.infinite_univ
    ((f.union (Set.finite_of_encard_le_coe c)).subset fun y _ => em _)

theorem computableConditionGt (l : List AlgebraicNumbers) : ComputableCondition_4 id fun b : ℕ => ∀ z ∈ l, z ∈ ElimExpCondition b := by
  obtain ⟨S, -, h⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff_2
  exact .val (S l).2 fun z hz => ((h l).2 z).1 ((h l).1 z hz)

theorem commuteInProof.xMemSpan {P : AlgebraicNumbers → Prop} (h : commuteInProof (RingHom.id AlgebraicNumbers) fun x : Unit → AlgebraicNumbers => P (x ()))
    (hf : {y | P y}.Finite) : ComputableCondition_4 id fun b : ℕ => ∀ y, P y → y ∈ ElimExpCondition b := by
  obtain ⟨S, h1, h2⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff
  refine .existsEncArr ((IsHomogeneousCondition.decide (ε := RingHom.id AlgebraicNumbers) (P := fun b (x : Unit → AlgebraicNumbers) =>
    P (x ()) → ∃ z ∈ S b, x () = z) (.instMaxInProof (IsHomogeneousCondition.comp h (.const ()))
      (IsHomogeneousCondition.computableMem (P := fun (a : ℕ × AlgebraicNumbers) _ (x : Unit → AlgebraicNumbers) => x () = a.2)
        (matrixInProof_24.eq (.existsArithmeticAbelianHeights ()) (matrixInProof_24.coeffEqSupport (c := fun a : ℕ × AlgebraicNumbers => a.2) .snd)) h1))).of_eq fun b => ?_).to_re ?_
  · simp only [exists_eq_right', h2, id]
    exact ⟨fun h y => h fun _ => y, fun h x => h _⟩
  · obtain ⟨b, hb⟩ := OptionToListOptionSomeIffTheory.existsNilCons_2 hf.toFinset.toList
    exact ⟨b, fun y hy => hb y (by simpa using hy)⟩

theorem algebraicNumbersEqIntermediate (l : List AlgebraicNumbers) : ComputableCondition_4 id fun θ : AlgebraicNumbers =>
    gen θ = IntermediateField.adjoin ℚ {x | x ∈ l} := by
  obtain ⟨J, h1, h2⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIffRingAut matrixIdentityAlgebraicNumbers
  have : Finite {q | q ∈ l} := l.finite_toSet
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {q | q ∈ l}) :=
    IntermediateField.finiteDimensional_adjoin fun q _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic q).isIntegral
  have : NumberField (IntermediateField.adjoin ℚ {q | q ∈ l}) := ⟨⟩
  refine .existsEncArr ((affineHeightIdeal.computablePredGt_2 (affineHeightIdeal.computablePredGt_3 (r := fun (θ : AlgebraicNumbers) z => z ∈ gen θ)
      (affineHeightIdeal.computablePredGt (AndIffRightOfImpDecideEqTrueEqTheory.computablePredGtGen matrixIdentityAlgebraicNumbers) .id) (.const l))
    (affineHeightIdeal.computablePredGt_3 (r := fun (θ : AlgebraicNumbers) spanUniv_3 => spanUniv_3 = [θ]) (affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop))
      (l := fun θ => J (l, [θ])) (by fun_prop))).of_eq fun θ => ?_).to_re
    ((appIdentity_2 _).imp fun _ => Eq.symm)
  obtain ⟨α, hα⟩ := appIdentity_2 (IntermediateField.adjoin ℚ {q | q ∈ l})
  have m : ∀ z ∈ l, z ∈ gen α := fun z hz => hα ▸ IntermediateField.subset_adjoin _ _ hz
  refine ⟨fun ⟨a, b⟩ => le_antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 a), fun e => ⟨fun z hz => ?_, fun spanUniv_3 hy => ?_⟩⟩
  · rw [hα, OptionToListOptionSomeIffTheory.zIdentity_34]
    exact fun g hg => by
      simpa using b _ ((h2 _ _ _).2 ⟨g, fun z hz => OptionToListOptionSomeIffTheory.zIdentity_34.1 (m z hz) g hg, rfl⟩)
  · exact (show gen θ = _ from e) ▸ IntermediateField.subset_adjoin _ _ hz
  · obtain ⟨g, hg, rfl⟩ := (h2 _ _ _).1 hy
    have t : θ ∈ IntermediateField.adjoin ℚ {q | q ∈ l} :=
      (show gen θ = _ from e).le (IntermediateField.mem_adjoin_simple_self ℚ θ)
    have : ∀ z ∈ IntermediateField.adjoin ℚ {q | q ∈ l}, g z = z := fun z hz => by
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => exact hg x hx
      | algebraMap x => simp
      | add x y _ _ a b => rw [map_add, a, b]
      | inv x _ a => rw [map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, a, b]
    simp [this θ t]

theorem algebraicNumbersGtAlgebraMap {σ : Type} [Fintype σ] (S : Finset (MvPolynomial σ R)) :
    ComputableCondition_4 id fun l : List AlgebraicNumbers => ∀ m ∈ S, ∀ d, algebraMap R AlgebraicNumbers (m.coeff d) ∈ l := by
  refine .val (0 :: S.toList.flatMap fun m => m.support.toList.map fun d =>
    algebraMap R AlgebraicNumbers (m.coeff d)) fun m hm d => ?_
  by_cases c : d ∈ m.support
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, Finset.mem_toList.2 hm, List.mem_map.2 ⟨d, Finset.mem_toList.2 c, rfl⟩⟩)
  · rw [notMem_support_iff.1 c, map_zero]
    exact List.mem_cons_self

theorem valuationIdentityEqSpec [Fintype ι] {P : A → (ι → AlgebraicNumbers) → Prop}
    (h : IsHomogeneousCondition (Ω := fun _ => AlgebraicNumbers) (SingletonEmbeddingFamily (RingHom.id AlgebraicNumbers)) fun a _ x => P a x) (k : ∀ a, ∃ x, P a x) :
    ∃ x : A → ι → AlgebraicNumbers, (∀ j, Computable (x · j)) ∧ ∀ a, P a (x a) := by
  obtain ⟨l, l1, l2Impl⟩ := affineHeightIdeal.matrixIdentity_54
    (r := fun a (l : List AlgebraicNumbers) => P a fun j => l.getD (Fintype.equivFin ι j) 0)
    (IsHomogeneousCondition.relativeInequalityAtEmpty (ε := RingHom.id AlgebraicNumbers) ((h.comp (g := fun a : A × List AlgebraicNumbers => a.1) .fst).subst
      fun j => matrixInProof_24.coeffEqSupport (c := fun a : A × List AlgebraicNumbers => a.2.getD (Fintype.equivFin ι j) 0)
        (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; fun_prop))) fun a => by
    obtain ⟨x, hx⟩ := k a
    exact ⟨List.ofFn fun i => x ((Fintype.equivFin ι).symm i), by simpa using hx⟩
  exact ⟨fun a j => (l a).getD (Fintype.equivFin ι j) 0, fun j => by fun_prop, l2Impl⟩

end ComputableAlgebraicNumbers
