import P.TranscendenceValuations.AckermannDegreeBounds.OptionSubtypeNeSymmSelfOptionSubtypeNe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.K
open MvPolynomial Module Set
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem aevalIff_15 {y : ι → Ω} {P : MvPolynomial ι k} : P ∈ colLeSpan k y ↔ aeval y P = 0 := RingHom.mem_ker
theorem existsIrreducible {I : Ideal (MvPolynomial ι k)} (hI : I.IsPrime) {P} (h : P ∈ I) (h0 : P ≠ 0) : ∃ R ∈ I, Irreducible R :=
  (hI.exists_mem_prime_of_ne_bot fun e => h0 (e.le h)).imp fun _ h => ⟨h.1, h.2.irreducible⟩
omit [Fintype ι] in
theorem degreeOfBound {R P : MvPolynomial σ k} (h : R ∣ P) (h0 : P ≠ 0) (l : σ) : R.degreeOf l ≤ P.degreeOf l := by
  obtain ⟨Q, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
  exact Nat.le_add_right _ _
omit [Fintype ι] in
theorem renameEqZero_2 (f : τ → σ) (P : MvPolynomial τ k) {l : σ} (h : ∀ a, f a ≠ l) : (rename f P).degreeOf l = 0 := by
  classical
  refine not_not.1 (mt mem_vars_iff_degreeOf_ne_zero.2 fun m => ?_)
  obtain ⟨a, -, e⟩ := Finset.mem_image.1 (vars_rename _ _ m)
  exact h a e
omit [Fintype ι] in
theorem mvPolynomialMemIntermediateField (F : Type) [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω] (z : ι → Ω)
    (P : MvPolynomial ι k) : aeval z P ∈ adjoin F (range z) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k F]; exact IntermediateField.algebraMap_mem _ _
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p i a => rw [map_mul, aeval_X]; exact mul_mem a (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
omit [Fintype ι] in
theorem AlgImpl.keyMvPolynomial {t : σ → Ω} {a : Ω} (φ : Ω →ₐ[k] Ω') (h : AlgImpl k (φ ∘ t) (φ a)) : AlgImpl k t a := by
  rw [AlgImpl, range_comp, ← AlgHom.map_adjoin] at h
  exact IsAlgebraic.of_ringHom_of_comp_eq (φ.subalgebraMap _).toRingHom φ.toRingHom h (φ.subalgebraMap_surjective _)
    φ.injective rfl
theorem irreducibleIff [CharZero k] [Fintype σ] (hT : 1 ≤ T) (hS : TotalDegreeTopCondition S T) (y : Option σ → MvPolynomial ι k)
    (hy : ∀ a, (y a).totalDegree ≤ T) {z : ι → Ω} (hz : Top S z) (hi : AlgebraicIndependent k fun a => aeval z (y (some a)))
    (ha : ∀ i, AlgImpl k (fun a => aeval z (y (some a))) (z i)) : ∃ R : MvPolynomial (Option σ) k, Irreducible R ∧
      R.totalDegree ≤ (Fintype.card ι + 1) * T ^ Fintype.card ι ∧ ∀ P, aeval (fun a => aeval z (y a)) P = 0 ↔ R ∣ P := by
  classical
  obtain ⟨P₀, p1, p0⟩ : ∃ P : MvPolynomial (Option σ) k, aeval (fun a => aeval z (y a)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    have := (aEqZero_3.1 (algebraicIndependent_iff.2 h)).trans ((finrankBound_2 fun a => (algAeval z _).trans ha).trans (cardBound_22 _))
    rw [Fintype.card_option] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  obtain ⟨R, tendstoGtAtTop, hR⟩ := existsIrreducible (I := colLeSpan k fun a => aeval z (y a)) (RingHom.ker_isPrime _) (aevalIff_15.2 p1) p0
  rw [aevalIff_15] at tendstoGtAtTop
  have cd : ∀ l : Option σ, Fintype.card {b // b ≠ l} = Fintype.card σ := fun l => by simp
  have natDegreeBound := (algebraicIndependentIdentity (y := fun a => aeval z (y a)) none (aEqZero_3.2 ((Nat.cast_le.2 (cd none).le).trans ((aEqZero_3.1 hi).trans
    (finrankBound_2 (t := fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) fun a =>
      algInProof (fun b : {b : Option σ // b ≠ none} => aeval z (y b.1)) ⟨some a, Option.some_ne_none a⟩)))) hR tendstoGtAtTop).1
  refine ⟨R, hR, Finset.sup_le fun m hm => ?_, fun P => ⟨natDegreeBound P, fun ⟨Q, e⟩ => by rw [e, map_mul, tendstoGtAtTop, zero_mul]⟩⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  refine (Finset.sum_le_card_nsmul _ _ (T ^ Fintype.card ι) fun l _ => (monomial_le_degreeOf l hm).trans ?_).trans
    (Nat.mul_le_mul_right _ (by
      rw [Finset.card_univ, Fintype.card_option]
      exact Nat.succ_le_succ (Nat.cast_le.1 ((aEqZero_3.1 hi).trans ((finrankBound_2 fun a => algAeval z _).trans (cardBound_22 z))))))
  by_cases d : R.degreeOf l = 0
  · exact d.trans_le (Nat.zero_le _)
  have ilImpl : AlgebraicIndependent k fun b : {b // b ≠ l} => aeval z (y b) := algebraicIndependent_iff.2 fun P hP =>
    by_contra fun n => d (Nat.le_zero.1 ((degreeOfBound (natDegreeBound (rename Subtype.val P) (by rwa [aeval_rename]))
      (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) l).trans_eq
        (renameEqZero_2 _ _ fun a => a.2)))
  have al : ∀ i, AlgImpl k (fun b : {b // b ≠ l} => aeval z (y b)) (z i) := fun i => by_contra fun n => by
    have := (aEqZero_3.1 (AlgebraicIndependent.option_iff.2 ⟨ilImpl, n⟩)).trans ((finrankBound_2 (t := fun a => aeval z (y (some a))) (by
      rintro (_ | b); exacts [ha i, (algAeval z _).trans ha])).trans (cardBound_22 _))
    rw [Fintype.card_option, cd] at this
    exact Nat.not_succ_le_self _ (Nat.cast_le.1 this)
  let φ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  obtain ⟨F, _, _, _, _, f1, f2⟩ := (algebraicIndependentIdentity (y := φ ∘ fun a => aeval z (y a)) l (ilImpl.map' φ.injective) hR
    (by rw [ValuationHeightToolkit.aLeCard.aevalIdentity_27, tendstoGtAtTop, map_zero])).2
  obtain ⟨_, f3Impl⟩ := finiteDimensionalLeCard_2 hT hS (fun b : {b // b ≠ l} => y b) (fun b => hy b) (hz.map φ)
    (fun i => by simp only [ValuationHeightToolkit.aLeCard.aevalIdentity_27]; exact (al i).map φ) F fun b => by rw [ValuationHeightToolkit.aLeCard.aevalIdentity_27]; exact f1 b b.2
  have mem := mvPolynomialMemIntermediateField F (φ ∘ z) (y l)
  rw [ValuationHeightToolkit.aLeCard.aevalIdentity_27] at mem
  have := (minpoly.natDegree_le (⟨_, mem⟩ : adjoin F (range (φ ∘ z)))).trans f3Impl
  rw [IntermediateField.minpoly_eq] at this
  exact f2.ge.trans this
theorem derivIdealSheafIterate_pow_le {T : ℕ} (hT : 2 ≤ T) (n : ℕ) : (n + 1) * T ^ n ≤ T ^ (2 * n) := by
  rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hT)

theorem nonsingularInProof : idealMvPowerSeries_3 := fun ι κ _ _ => ⟨2 * Fintype.card ι, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, j1Impl, j2Impl⟩ := submoduleEqLinearMap (k := AlgebraicClosureCarrier) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (j1Impl.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, i1Impl, i2Impl⟩ := submoduleEqLinearMap (k := AlgebraicClosureCarrier) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (aEqZero_3.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((aEqZero_3.1 j1Impl).trans (finrankBound_2 fun a => algInProof
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, addBound⟩ := irreducibleIff (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz i1Impl fun i => by simpa using i2Impl (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have singleMembership : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) AlgebraicClosureCarrier,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (j2Impl l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f singleMembership fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((degreeOfBound ((addBound (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ singleMembership
        (e.trans (map_zero _).symm))) a).trans_eq (renameEqZero_2 _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (derivIdealSheafIterate_pow_le hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (addBound _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩

theorem algebraicClosureInProof_14 (F : Type) [Field F] [Algebra F Ω] [Algebra F Ω'] [IsAlgClosed Ω] : Nonempty (algebraicClosure F Ω' →ₐ[F] Ω) :=
  ⟨IsAlgClosed.lift⟩
omit [Fintype ι] in
theorem algebraMapIdentity_9 [IsAlgClosed Ω] {z : ι → Ω'} (e : σ → ι) (hi : AlgebraicIndependent k (z ∘ e)) (ha : ∀ i, AlgImpl k (z ∘ e) (z i))
    {t : σ → Ω} (ht : AlgebraicIndependent k t) : ∃ z' : ι → Ω, colLeSpan k z' = colLeSpan k z ∧ z' ∘ e = t ∧ ∀ i, AlgImpl k t (z' i) := by
  let g : adjoin k (range (z ∘ e)) →ₐ[k] Ω := (IntermediateField.val _).comp (hi.aevalEquivField.symm.trans ht.aevalEquivField).toAlgHom
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (adjoin k (range (z ∘ e))) Ω := .of_algebraMap_eq fun c => (g.commutes c).symm
  obtain ⟨j⟩ := algebraicClosureInProof_14 (Ω := Ω) (Ω' := Ω') (adjoin k (range (z ∘ e)))
  let v := (algebraicClosure (adjoin k (range (z ∘ e))) Ω').val.restrictScalars k
  let y : ι → algebraicClosure (adjoin k (range (z ∘ e))) Ω' := fun i =>
    ⟨z i, mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (ha i))⟩
  have e1 : j.restrictScalars k ∘ y ∘ e = t := funext fun a => by
    have := j.commutes (hi.aevalEquivField (algebraMap (MvPolynomial σ k) _ (X a)))
    refine (congrArg j (Subtype.ext ?_)).trans (this.trans ?_)
    · exact ((hi.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _)).symm
    · exact (congrArg (fun x => (ht.aevalEquivField x : Ω)) (hi.aevalEquivField.symm_apply_apply _)).trans
        ((ht.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _))
  refine ⟨j.restrictScalars k ∘ y, (ValuationHeightToolkit.aLeCard.comapIdentity_7 _ y).trans (ValuationHeightToolkit.aLeCard.comapIdentity_7 v y).symm, e1, fun i => ?_⟩
  rw [← e1]
  exact (AlgImpl.keyMvPolynomial (t := y ∘ e) (a := y i) v (ha i)).map (j.restrictScalars k)
theorem cardBound_70 [CharZero k] (hT : 2 ≤ T) (hS : TotalDegreeTopCondition S T) (s : Finset (Ideal (MvPolynomial ι k)))
    (hs : ↑s ⊆ (Ideal.span S).minimalPrimes) : s.card ≤ T ^ (2 * Fintype.card ι) := by
  classical
  obtain ⟨K, _, _, _, x, hx⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (k := k) (ι := ι) Ideal.isPrime_bot
  have h := fun I : Finset ι => topEqAlg (one_le_two.trans hT) hS (fun i : I => X i.1)
    (fun i => (totalDegree_X _).trans_le (by omega)) fun i : I => x i
  refine (Finset.card_le_card (t := Finset.univ.biUnion fun I => (finite_of_encard_le_coe (h I)).toFinset.image (colLeSpan k))
    fun Q hQ => ?_).trans ((Finset.card_biUnion_le_card_mul _ _ (T ^ Fintype.card ι) fun I _ => Finset.card_image_le.trans
      (Nat.cast_le.1 ((Finite.encard_eq_coe_toFinset_card _).ge.trans (h I)))).trans ?_)
  · obtain ⟨L, _, _, _, z, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 (hs hQ).1.1
    obtain ⟨I, -, i1Impl, i2Impl⟩ := submoduleEqLinearMap (k := k) z (J := ∅) algebraicIndependent_empty_type
    obtain ⟨z', a, b, c⟩ := algebraMapIdentity_9 (z := z) ((↑) : I → ι) i1Impl i2Impl ((algebraicIndependent_iff.2 fun P h => hx.le (aevalIff_15.2 h)).comp
      ((↑) : I → ι) Subtype.val_injective)
    exact Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, Finset.mem_image.2 ⟨z', (Finite.mem_toFinset _).2
      ⟨topIffIdeal.2 (by rw [a]; exact hs hQ), by simp only [aeval_X]; exact b, c⟩, a⟩⟩
  · rw [Finset.card_univ, Fintype.card_finset, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT _)
theorem latticeInProof_4 : MvPolynomialIdealCondition := fun ι _ => ⟨2 * Fintype.card ι, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, cardBound_70 hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (topIffIdeal.1 hz), fun a ha => by
      haveI : (colLeSpan AlgebraicClosureCarrier a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := colLeSpan AlgebraicClosureCarrier a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, topIffIdeal.2 hQ, le⟩⟩⟩

end
end ProjectiveDynamics.K
